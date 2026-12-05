module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svyatoslav Gryaznov, Pavel Pudlák, Navid
   Talebanfard, "Linear Branching Programs and Directional Affine Extractors",
   lipics-ccc-2022-4, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.4. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Defs.Filter
public import Papers.lipics_ccc_2022_4.Defs
public import Papers.lipics_ccc_2022_4.FullPrograms
public import Papers.lipics_ccc_2022_4.MixednessAndTrees
public import Papers.lipics_ccc_2022_4.TraceAndExtractors

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average-Case Lower Bounds for Strongly Read-Once Linear Branching Programs

This module formalizes Section 5 (Theorem 17, Claim 18, and Corollary 19) of Svyatoslav Gryaznov,
Pavel Pudlák, and Navid Talebanfard, *Linear Branching Programs and Directional Affine Extractors*
(LIPIcs CCC 2022, Vol. 234, pp. 4:1--4:16, DOI: `10.4230/LIPIcs.CCC.2022.4`):

- **Claim 18** (`claim_18_cosets` and BP-level `claim_18`): at any frontier node `v` of depth
  `n - d` reached by `k` paths in a full, weakly read-once, effectively strongly read-once linear
  branching program computing `g`, at least `(k * 2^d / 2) * (1 - √(ε + 1/k))` inputs passing
  through `v` satisfy `f(x) ≠ g(x)`.
- **Theorem 17** (`theorem_17`): if `f : 𝔽₂ⁿ → 𝔽₂` is a directional affine extractor for dimension
  `d` with bias `ε < 1/2`, then every `g` computed by a strongly read-once linear branching program
  of size at most `ε * 2^(n - d - 1)` satisfies `relDist f g ≥ (1 - √(2ε)) / 2`.
- **Corollary 19** (`corollary_19`, `corollary_19_rpow`, `corollary_19_asymptotic`): explicit
  average-case hardness of the trilinear trace function `Tr(φ(x) · φ(y) · φ(z))` against strongly
  read-once linear branching programs of size at most `2^(n/3 - o(n))`.
- **Non-vacuity** (`exists_theorem_17_nonvacuous`): a concrete non-degenerate instantiation of
  Theorem 17 and Corollary 19 on `𝔽₂²¹` via `GaloisField 2 7`.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.lipics_ccc_2022_4

/-! ### Private Algebraic and `𝔽₂` Helpers -/

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem vec_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i; exact zmod2_add_self (x i)

private theorem vec_add_cancel_right {n : ℕ} (x y : Fin n → ZMod 2) : x + y + y = x := by
  rw [add_assoc, vec_add_self, add_zero]

private theorem vec_sub_eq_add {n : ℕ} (x y : Fin n → ZMod 2) : x - y = x + y := by
  ext i
  change x i - y i = x i + y i
  rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
    rcases zmod2_eq_zero_or_one (y i) with hy | hy <;> rw [hx, hy] <;> decide

private theorem vec_add_eq_zero_iff {n : ℕ} (x y : Fin n → ZMod 2) : x + y = 0 ↔ x = y := by
  constructor
  · intro h; simpa [vec_add_cancel_right] using congrArg (· + y) h
  · rintro rfl; exact vec_add_self x

private theorem indicator_ne_eq_boolSign (a b : ZMod 2) :
    (if a ≠ b then (1 : ℝ) else 0) = (1 - boolSign (a + b)) / 2 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rw [show (0 : ZMod 2) + 0 = 0 by decide, boolSign_zero]; norm_num
  · rw [show (0 : ZMod 2) + 1 = 1 by decide, boolSign_one,
      ite_eq_left_iff.mpr (fun hc => absurd (by decide : (0 : ZMod 2) ≠ 1) hc)]; norm_num
  · rw [show (1 : ZMod 2) + 0 = 1 by decide, boolSign_one,
      ite_eq_left_iff.mpr (fun hc => absurd (by decide : (1 : ZMod 2) ≠ 0) hc)]; norm_num
  · rw [show (1 : ZMod 2) + 1 = 0 by decide, boolSign_zero]; norm_num

private theorem biasOn_eq {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (S : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) [d : DecidablePred (· ∈ S)] :
    biasOn f S =
      |(∑ x ∈ Finset.univ.filter (· ∈ S), boolSign (f x)) /
        ((Finset.univ.filter (· ∈ S)).card : ℝ)| := by
  have hfilt : @Finset.filter _ (· ∈ S) (Classical.decPred (· ∈ S)) Finset.univ =
      @Finset.filter _ (· ∈ S) d Finset.univ := by ext x; simp
  change |(∑ x ∈ @Finset.filter _ (· ∈ S) (Classical.decPred (· ∈ S)) Finset.univ,
      boolSign (f x)) /
    ((@Finset.filter _ (· ∈ S) (Classical.decPred (· ∈ S)) Finset.univ).card : ℝ)| = _
  rw [hfilt]

private theorem relDist_eq {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) :
    relDist f g =
      ((Finset.univ.filter (fun x : Fin n → ZMod 2 => f x ≠ g x)).card : ℝ) / (2 : ℝ) ^ n :=
  rfl

private theorem card_filter_submodule {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred (· ∈ V)] :
    (Finset.univ.filter (fun z : Fin n → ZMod 2 => z ∈ V)).card =
      2 ^ Module.finrank (ZMod 2) V := by
  have h1 : (Finset.univ.filter (fun z : Fin n → ZMod 2 => z ∈ V)).card = Fintype.card V := by
    rw [Fintype.card_subtype]
  have h2 := Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
  rw [ZMod.card] at h2
  exact h1.trans h2

private theorem sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have h0 : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have h1 : ∀ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
        (s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := by
      intro x _
      rw [Finset.sum_congr rfl (fun y _ => by ring : ∀ y ∈ s,
            (f x - f y) ^ 2 = (f x) ^ 2 - 2 * f x * f y + (f y) ^ 2),
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ x ∈ s, 2 * f x * (∑ y ∈ s, f y) = 2 * (∑ x ∈ s, f x) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [hmid]; ring
  linarith

/-! ### Section 1: Claim 18 (Algebraic Coset Version) -/

private theorem coset_dirDeriv_sum_le {n d : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsDirectionalAffineExtractor d ε f)
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) [DecidablePred (· ∈ V)]
    (hdim : Module.finrank (ZMod 2) V = d)
    {ai aj : Fin n → ZMod 2} (hdisj : ai + aj ∉ V) :
    ∑ z ∈ Finset.univ.filter (fun z : Fin n → ZMod 2 => z ∈ V),
        boolSign (f (z + ai) + f (z + aj)) ≤ ε * (2 : ℝ) ^ d := by
  classical
  let S : AffineSubspace (ZMod 2) (Fin n → ZMod 2) := AffineSubspace.mk' aj V
  have hne : ai + aj ≠ 0 := fun h0 => hdisj (h0 ▸ V.zero_mem)
  have hbias : biasOn (dirDeriv (ai + aj) f) S ≤ ε :=
    hf (ai + aj) hne S ⟨aj, AffineSubspace.self_mem_mk' aj V⟩
      (by rw [affineDim_eq_finrank, AffineSubspace.direction_mk', hdim])
  let Vf := Finset.univ.filter (fun z : Fin n → ZMod 2 => z ∈ V)
  let Sf := Finset.univ.filter (fun x : Fin n → ZMod 2 => x ∈ S)
  have hmem_S : ∀ x : Fin n → ZMod 2, x ∈ S ↔ x + aj ∈ V := fun x => by
    change x -ᵥ aj ∈ V ↔ x + aj ∈ V
    rw [vsub_eq_sub, vec_sub_eq_add]
  have hmap : ∀ z ∈ Vf, z + aj ∈ Sf := fun z hz => by
    simp only [Vf, Sf, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rwa [hmem_S, vec_add_cancel_right]
  have hinj : Set.InjOn (fun z : Fin n → ZMod 2 => z + aj) (Vf : Set (Fin n → ZMod 2)) :=
    fun z1 _ z2 _ h => by simpa [vec_add_cancel_right] using congrArg (· + aj) h
  have hsurj : Set.SurjOn (fun z : Fin n → ZMod 2 => z + aj) (Vf : Set _) (Sf : Set _) := by
    intro x hx
    simp only [Sf, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨x + aj, ?_, vec_add_cancel_right x aj⟩
    simp only [Vf, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hmem_S x).mp hx
  have hsum_eq : ∑ z ∈ Vf, boolSign (f (z + ai) + f (z + aj)) =
      ∑ x ∈ Sf, boolSign (dirDeriv (ai + aj) f x) := by
    refine Finset.sum_nbij (fun z => z + aj) hmap hinj hsurj fun z _ => ?_
    rw [dirDeriv_apply]
    have harg : z + aj + (ai + aj) = z + ai := by
      calc z + aj + (ai + aj) = z + ai + (aj + aj) := by abel
        _ = z + ai := by rw [vec_add_self, add_zero]
    rw [harg]
  have hcard_eq : Sf.card = 2 ^ d := by
    rw [← Finset.card_nbij (fun z => z + aj) hmap hinj hsurj, card_filter_submodule V, hdim]
  rw [biasOn_eq] at hbias
  have hcard_pos : (0 : ℝ) < (Sf.card : ℝ) := by rw [hcard_eq]; positivity
  rw [abs_div, abs_of_pos hcard_pos, div_le_iff₀ hcard_pos] at hbias
  have hcard_real : (Sf.card : ℝ) = (2 : ℝ) ^ d := by rw [hcard_eq]; norm_cast
  rw [hcard_real] at hbias
  rw [hsum_eq]
  exact (le_abs_self _).trans hbias

/-- **Claim 18 (Coset form)**: for a directional affine extractor `f` for dimension `d` with bias
`ε ≥ 0`, a `d`-dimensional subspace `V ⊆ 𝔽₂ⁿ`, and `k ≥ 1` disjoint cosets `V + aᵢ` on which `g`
takes identical values at corresponding points `z + aᵢ` (`z ∈ V`), the total number of inputs in
`⋃ᵢ (V + aᵢ)` where `f ≠ g` is at least `(k * 2^d / 2) * (1 - √(ε + 1/k))`. -/
theorem claim_18_cosets {n d k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 ≤ ε)
    {f g : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsDirectionalAffineExtractor d ε f)
    (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hdim : Module.finrank (ZMod 2) V = d)
    (a : Fin k → Fin n → ZMod 2)
    (hdisj : ∀ i j : Fin k, i ≠ j → a i + a j ∉ V)
    (hg : ∀ (z : Fin n → ZMod 2), z ∈ V → ∀ i j : Fin k, g (z + a i) = g (z + a j)) :
    let := Classical.decPred (· ∈ V)
    ((k : ℝ) * (2 : ℝ) ^ d / 2) * (1 - Real.sqrt (ε + 1 / (k : ℝ))) ≤
      (((Finset.univ : Finset (Fin k)).sum fun i =>
        (Finset.univ.filter
          (fun z : Fin n → ZMod 2 => z ∈ V ∧ f (z + a i) ≠ g (z + a i))).card : ℕ) : ℝ) := by
  dsimp only
  let := Classical.decPred (· ∈ V)
  by_cases hk1 : k = 1
  · subst hk1
    have h1 : (1 : ℝ) ≤ Real.sqrt (ε + 1 / (1 : ℝ)) := by
      rw [div_one]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (ε + 1) := Real.sqrt_le_sqrt (by linarith)
    have hnonpos : ((1 : ℕ) : ℝ) * (2 : ℝ) ^ d / 2 *
        (1 - Real.sqrt (ε + 1 / ((1 : ℕ) : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simp only [Nat.cast_one]; linarith)
    exact hnonpos.trans (Nat.cast_nonneg _)
  let Vf : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun z => z ∈ V)
  have hVf_card_real : (Vf.card : ℝ) = (2 : ℝ) ^ d := by
    rw [card_filter_submodule V, hdim]; norm_cast
  let c0 : (Fin n → ZMod 2) → ℕ :=
    fun z => (Finset.univ.filter (fun i : Fin k => f (z + a i) = 0)).card
  let c1 : (Fin n → ZMod 2) → ℕ :=
    fun z => (Finset.univ.filter (fun i : Fin k => f (z + a i) = 1)).card
  have hc01 : ∀ z, c0 z + c1 z = k := fun z => by
    have hdis : Disjoint (Finset.univ.filter (fun i : Fin k => f (z + a i) = 0))
        (Finset.univ.filter (fun i : Fin k => f (z + a i) = 1)) := by
      rw [Finset.disjoint_filter]; intro i _ h0 h1; rw [h0] at h1
      exact (by decide : (0 : ZMod 2) ≠ 1) h1
    have hunion : Finset.univ.filter (fun i : Fin k => f (z + a i) = 0) ∪
        Finset.univ.filter (fun i : Fin k => f (z + a i) = 1) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact zmod2_eq_zero_or_one (f (z + a i))
    have := Finset.card_union_of_disjoint hdis
    rw [hunion, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  let mz : (Fin n → ZMod 2) → ℕ := fun z => min (c0 z) (c1 z)
  let m : ℕ := ∑ z ∈ Vf, mz z
  have hm_le_wrong : m ≤ (Finset.univ : Finset (Fin k)).sum fun i =>
      (Finset.univ.filter (fun z : Fin n → ZMod 2 => z ∈ V ∧ f (z + a i) ≠ g (z + a i))).card := by
    have hswap : (∑ i : Fin k, (Finset.univ.filter
          (fun z : Fin n → ZMod 2 => z ∈ V ∧ f (z + a i) ≠ g (z + a i))).card) =
        ∑ z ∈ Vf, (Finset.univ.filter (fun i : Fin k => f (z + a i) ≠ g (z + a i))).card := by
      have hL : ∀ i : Fin k,
          (Finset.univ.filter
            (fun z : Fin n → ZMod 2 => z ∈ V ∧ f (z + a i) ≠ g (z + a i))).card =
          ∑ z ∈ Vf, if f (z + a i) ≠ g (z + a i) then 1 else 0 := fun i => by
        rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext z; simp [Vf]
      rw [Finset.sum_congr rfl (fun i _ => hL i), Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hswap]
    refine Finset.sum_le_sum fun z hz => ?_
    have hzV : z ∈ V := (Finset.mem_filter.mp hz).2
    let i0 : Fin k := ⟨0, by omega⟩
    rcases zmod2_eq_zero_or_one (g (z + a i0)) with hval | hval
    · have hfilt : Finset.univ.filter (fun i : Fin k => f (z + a i) ≠ g (z + a i)) =
          Finset.univ.filter (fun i : Fin k => f (z + a i) = 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hg z hzV i i0, hval]
        rcases zmod2_eq_zero_or_one (f (z + a i)) with h | h <;> rw [h] <;> decide
      rw [hfilt]; exact min_le_right _ _
    · have hfilt : Finset.univ.filter (fun i : Fin k => f (z + a i) ≠ g (z + a i)) =
          Finset.univ.filter (fun i : Fin k => f (z + a i) = 0) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hg z hzV i i0, hval]
        rcases zmod2_eq_zero_or_one (f (z + a i)) with h | h <;> rw [h] <;> decide
      rw [hfilt]; exact min_le_left _ _
  have hm_upper : (m : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ d / 2 := by
    have h2m : 2 * m ≤ k * Vf.card := by
      calc 2 * m = ∑ z ∈ Vf, 2 * mz z := by rw [Finset.mul_sum]
        _ ≤ ∑ _z ∈ Vf, k := Finset.sum_le_sum fun z _ => by
          have h01 := hc01 z
          have hle1 : mz z ≤ c0 z := min_le_left _ _
          have hle2 : mz z ≤ c1 z := min_le_right _ _
          omega
        _ = k * Vf.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h2mr : (2 * m : ℝ) ≤ (k * Vf.card : ℝ) := by exact_mod_cast h2m
    rw [hVf_card_real] at h2mr; linarith
  let E : ℝ := ∑ z ∈ Vf, ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
    if f (z + a i) ≠ f (z + a j) then (1 : ℝ) else 0
  have hE_eq : E = 2 * ((k : ℝ) * (m : ℝ) - ∑ z ∈ Vf, ((mz z : ℝ)) ^ 2) := by
    have hinner : ∀ z ∈ Vf,
        (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          if f (z + a i) ≠ f (z + a j) then (1 : ℝ) else 0) =
        2 * ((k : ℝ) * (mz z : ℝ) - ((mz z : ℝ)) ^ 2) := fun z _ => by
      have hterm : ∀ i : Fin k,
          (∑ j ∈ Finset.univ.erase i, if f (z + a i) ≠ f (z + a j) then (1 : ℝ) else 0) =
          (if f (z + a i) = 0 then (c1 z : ℝ) else (c0 z : ℝ)) := fun i => by
        have hadd := Finset.add_sum_erase Finset.univ
          (fun j : Fin k => if f (z + a i) ≠ f (z + a j) then (1 : ℝ) else 0) (Finset.mem_univ i)
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add] at hadd
        rw [hadd]
        rcases zmod2_eq_zero_or_one (f (z + a i)) with hi | hi
        · simp only [hi, ↓reduceIte]
          have hcg : ∀ j ∈ (Finset.univ : Finset (Fin k)),
              (if (0 : ZMod 2) ≠ f (z + a j) then (1 : ℝ) else 0) =
              (if f (z + a j) = 1 then (1 : ℝ) else 0) := fun j _ => by
            rcases zmod2_eq_zero_or_one (f (z + a j)) with hj | hj <;> rw [hj] <;> simp
          rw [Finset.sum_congr rfl hcg, Finset.sum_boole]
        · simp only [hi, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
          have hcg : ∀ j ∈ (Finset.univ : Finset (Fin k)),
              (if (1 : ZMod 2) ≠ f (z + a j) then (1 : ℝ) else 0) =
              (if f (z + a j) = 0 then (1 : ℝ) else 0) := fun j _ => by
            rcases zmod2_eq_zero_or_one (f (z + a j)) with hj | hj <;> rw [hj] <;> simp
          rw [Finset.sum_congr rfl hcg, Finset.sum_boole]
      rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      have hsplit : (∑ i : Fin k, if f (z + a i) = 0 then (c1 z : ℝ) else (c0 z : ℝ)) =
          (c0 z : ℝ) * (c1 z : ℝ) + (c1 z : ℝ) * (c0 z : ℝ) := by
        rw [Finset.sum_congr rfl (fun i _ => by
            rcases zmod2_eq_zero_or_one (f (z + a i)) with hi | hi <;> rw [hi] <;> simp :
            ∀ i ∈ (Finset.univ : Finset (Fin k)),
              (if f (z + a i) = 0 then (c1 z : ℝ) else (c0 z : ℝ)) =
              (if f (z + a i) = 0 then (1 : ℝ) else 0) * (c1 z : ℝ) +
              (if f (z + a i) = 1 then (1 : ℝ) else 0) * (c0 z : ℝ)),
          Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          Finset.sum_boole, Finset.sum_boole]
      rw [hsplit]
      have hk_eq : (c0 z : ℝ) + (c1 z : ℝ) = (k : ℝ) := by exact_mod_cast hc01 z
      have hmz_mul : (c0 z : ℝ) * (c1 z : ℝ) = (k : ℝ) * (mz z : ℝ) - ((mz z : ℝ)) ^ 2 := by
        by_cases hle : c0 z ≤ c1 z
        · have hmzeq : (mz z : ℝ) = (c0 z : ℝ) := by simp [mz, min_eq_left hle]
          rw [hmzeq]; nlinarith
        · have hmzeq : (mz z : ℝ) = (c1 z : ℝ) := by simp [mz, min_eq_right (le_of_not_ge hle)]
          rw [hmzeq]; nlinarith
      linarith
    calc E = ∑ z ∈ Vf, 2 * ((k : ℝ) * (mz z : ℝ) - ((mz z : ℝ)) ^ 2) := Finset.sum_congr rfl hinner
      _ = 2 * ((k : ℝ) * (m : ℝ) - ∑ z ∈ Vf, ((mz z : ℝ)) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hm_cast : (m : ℝ) = ∑ z ∈ Vf, (mz z : ℝ) := by simp [m]
          rw [hm_cast]
  have hE_upper : E ≤ 2 * ((k : ℝ) * (m : ℝ) - (m : ℝ) ^ 2 / (2 : ℝ) ^ d) := by
    have hcs := sq_sum_le_card_mul_sum_sq_real Vf (fun z => (mz z : ℝ))
    have hm_cast : (∑ z ∈ Vf, (mz z : ℝ)) = (m : ℝ) := by simp [m]
    rw [hm_cast, hVf_card_real] at hcs
    have hdiv : (m : ℝ) ^ 2 / (2 : ℝ) ^ d ≤ ∑ z ∈ Vf, ((mz z : ℝ)) ^ 2 :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)).mpr (by linarith)
    linarith
  have hE_lower : (k : ℝ) * ((k : ℝ) - 1) * (2 : ℝ) ^ d * (1 - ε) / 2 ≤ E := by
    have hE_swap : E = ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ z ∈ Vf,
        if f (z + a i) ≠ f (z + a j) then (1 : ℝ) else 0 := by
      dsimp only [E]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hE_swap]
    have hpair : ∀ i : Fin k, ∀ j ∈ Finset.univ.erase i,
        (2 : ℝ) ^ d * (1 - ε) / 2 ≤
          ∑ z ∈ Vf, if f (z + a i) ≠ f (z + a j) then (1 : ℝ) else 0 := by
      intro i j hj
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [Finset.sum_congr rfl (fun z _ => indicator_ne_eq_boolSign (f (z + a i)) (f (z + a j))),
        ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        hVf_card_real]
      linarith [coset_dirDeriv_sum_le hf V hdim (hdisj i j hij)]
    have hsum1 : ∑ i : Fin k, ∑ _j ∈ Finset.univ.erase i, ((2 : ℝ) ^ d * (1 - ε) / 2) ≤
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          ∑ z ∈ Vf, if f (z + a i) ≠ f (z + a j) then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hpair i j hj
    have herase : ∀ i : Fin k, ((Finset.univ.erase i).card : ℝ) = (k : ℝ) - 1 := fun i => by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hk, Nat.cast_one]
    have hconst : ∑ i : Fin k, ∑ _j ∈ Finset.univ.erase i, ((2 : ℝ) ^ d * (1 - ε) / 2) =
        (k : ℝ) * ((k : ℝ) - 1) * (2 : ℝ) ^ d * (1 - ε) / 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, herase, Finset.card_univ, Fintype.card_fin]; ring
    linarith
  let M : ℝ := (k : ℝ) * (2 : ℝ) ^ d / 2
  have hM_nonneg : 0 ≤ M := by positivity
  have hMm_nonneg : 0 ≤ M - (m : ℝ) := by dsimp only [M]; linarith
  have hsq : (M - (m : ℝ)) ^ 2 ≤ M ^ 2 * (ε + 1 / (k : ℝ)) := by
    have hcomb : (k : ℝ) * ((k : ℝ) - 1) * (2 : ℝ) ^ d * (1 - ε) / 2 ≤
        2 * ((k : ℝ) * (m : ℝ) - (m : ℝ) ^ 2 / (2 : ℝ) ^ d) := hE_lower.trans hE_upper
    have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ (2 : ℝ) ^ d / 2 by positivity)
    have hL : (2 : ℝ) ^ d / 2 * ((k : ℝ) * ((k : ℝ) - 1) * (2 : ℝ) ^ d * (1 - ε) / 2) =
        M ^ 2 * (1 - 1 / (k : ℝ)) * (1 - ε) := by dsimp only [M]; field_simp
    have hR : (2 : ℝ) ^ d / 2 * (2 * ((k : ℝ) * (m : ℝ) - (m : ℝ) ^ 2 / (2 : ℝ) ^ d)) =
        M ^ 2 - (M - (m : ℝ)) ^ 2 := by dsimp only [M]; field_simp; ring
    rw [hL, hR] at hmul
    have hεk : 0 ≤ M ^ 2 * (ε / (k : ℝ)) := by positivity
    have hid : M ^ 2 - M ^ 2 * (1 - 1 / (k : ℝ)) * (1 - ε) + M ^ 2 * (ε / (k : ℝ)) =
        M ^ 2 * (ε + 1 / (k : ℝ)) := by field_simp; ring
    linarith
  have hsqrt : M - (m : ℝ) ≤ M * Real.sqrt (ε + 1 / (k : ℝ)) := by
    calc M - (m : ℝ) = Real.sqrt ((M - (m : ℝ)) ^ 2) := (Real.sqrt_sq hMm_nonneg).symm
      _ ≤ Real.sqrt (M ^ 2 * (ε + 1 / (k : ℝ))) := Real.sqrt_le_sqrt hsq
      _ = M * Real.sqrt (ε + 1 / (k : ℝ)) := by
          rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM_nonneg]
  have hm_real_le : (m : ℝ) ≤
      (((Finset.univ : Finset (Fin k)).sum fun i =>
        (Finset.univ.filter
          (fun z : Fin n → ZMod 2 => z ∈ V ∧ f (z + a i) ≠ g (z + a i))).card : ℕ) : ℝ) := by
    exact_mod_cast hm_le_wrong
  have : M * (1 - Real.sqrt (ε + 1 / (k : ℝ))) ≤ (m : ℝ) := by linarith
  exact this.trans hm_real_le

/-! ### Section 2: Path Uniqueness, Full-Program Direction, and BP-Level Claim 18 -/

private theorem PathFrom.rank_le {n : ℕ} {Out : Type} {P : LinearBP n Out}
    {u v : Fin P.size} (p : P.PathFrom u v) : P.rank v ≤ P.rank u := by
  induction p with
  | nil _ => exact le_rfl
  | @step u w v q c0 c1 b hs hw rest ih =>
    have hlt : P.rank w < P.rank u := by
      subst hw; split_ifs
      · exact P.rank_lt_zero u q c0 c1 hs
      · exact P.rank_lt_one u q c0 c1 hs
    omega

private theorem PathFrom.rank_lt_of_step {n : ℕ} {Out : Type} {P : LinearBP n Out}
    {u w v : Fin P.size} {q : LinearForm n} {c0 c1 : Fin P.size} {b : ZMod 2}
    (hs : P.step u = .query q c0 c1) (hw : w = if b = 0 then c0 else c1)
    (rest : P.PathFrom w v) : P.rank v < P.rank u := by
  have hlt : P.rank w < P.rank u := by
    subst hw; split_ifs
    · exact P.rank_lt_zero u q c0 c1 hs
    · exact P.rank_lt_one u q c0 c1 hs
  exact lt_of_le_of_lt (PathFrom.rank_le rest) hlt

private theorem PathFrom.eq_of_mem_affineSet {n : ℕ} {Out : Type} {P : LinearBP n Out}
    {u v : Fin P.size} {p1 p2 : P.PathFrom u v} {x : Fin n → ZMod 2}
    (h1 : x ∈ p1.affineSet) (h2 : x ∈ p2.affineSet) : p1 = p2 := by
  induction p1 with
  | nil u =>
    cases p2 with
    | nil _ => rfl
    | step _ _ _ _ hs hw rest => have := PathFrom.rank_lt_of_step hs hw rest; omega
  | @step u w1 v q c0 c1 b1 hs1 hw1 rest1 ih =>
    cases p2 with
    | nil _ => have := PathFrom.rank_lt_of_step hs1 hw1 rest1; omega
    | @step _ w2 _ q' c0' c1' b2 hs2 hw2 rest2 =>
      rw [hs1] at hs2
      obtain ⟨rfl, rfl, rfl⟩ := BPStep.query.inj hs2
      have hq1 : q x = b1 := (LinearBP.PathFrom.mem_affineSet _ x).mp h1 (q, b1) (by simp)
      have hq2 : q x = b2 := (LinearBP.PathFrom.mem_affineSet _ x).mp h2 (q, b2) (by simp)
      have hb : b1 = b2 := hq1.symm.trans hq2; subst hb
      have hw : w1 = w2 := hw1.trans hw2.symm; subst hw
      have h1' : x ∈ rest1.affineSet := fun qa hqa =>
        (LinearBP.PathFrom.mem_affineSet _ x).mp h1 qa (by simp [hqa])
      have h2' : x ∈ rest2.affineSet := fun qa hqa =>
        (LinearBP.PathFrom.mem_affineSet _ x).mp h2 qa (by simp [hqa])
      rw [ih h1' h2']

private theorem PathFrom.reachable_or_of_mem_affineSet {n : ℕ} {Out : Type} {P : LinearBP n Out}
    {u v1 v2 : Fin P.size} {p1 : P.PathFrom u v1} {p2 : P.PathFrom u v2} {x : Fin n → ZMod 2}
    (h1 : x ∈ p1.affineSet) (h2 : x ∈ p2.affineSet) :
    P.Reachable v1 v2 ∨ P.Reachable v2 v1 := by
  induction p1 with
  | nil _ => exact Or.inl ⟨p2⟩
  | @step u w1 v1 q c0 c1 b1 hs1 hw1 rest1 ih =>
    cases p2 with
    | nil _ => exact Or.inr ⟨.step q c0 c1 b1 hs1 hw1 rest1⟩
    | @step _ w2 _ q' c0' c1' b2 hs2 hw2 rest2 =>
      rw [hs1] at hs2
      obtain ⟨rfl, rfl, rfl⟩ := BPStep.query.inj hs2
      have hq1 : q x = b1 := (LinearBP.PathFrom.mem_affineSet _ x).mp h1 (q, b1) (by simp)
      have hq2 : q x = b2 := (LinearBP.PathFrom.mem_affineSet _ x).mp h2 (q, b2) (by simp)
      have hb : b1 = b2 := hq1.symm.trans hq2; subst hb
      have hw : w1 = w2 := hw1.trans hw2.symm; subst hw
      have h1' : x ∈ rest1.affineSet := fun qa hqa =>
        (LinearBP.PathFrom.mem_affineSet _ x).mp h1 qa (by simp [hqa])
      have h2' : x ∈ rest2.affineSet := fun qa hqa =>
        (LinearBP.PathFrom.mem_affineSet _ x).mp h2 qa (by simp [hqa])
      exact ih h1' h2'

private theorem PathFrom.finite_of_weaklyReadOnce_eff {n : ℕ} {Out : Type} {P : LinearBP n Out}
    (hw : P.IsWeaklyReadOnce) (hes : P.IsEffectivelyStronglyReadOnce) (v : Fin P.size) :
    Finite (P.PathFrom P.source v) := by
  let f : P.PathFrom P.source v → (Fin n → ZMod 2) :=
    fun p => Classical.choose (P.exists_effCanonicalRep hw hes p)
  have hf_inj : Function.Injective f := fun p1 p2 heq => by
    have h1 : f p1 ∈ p1.affineSet :=
      (Classical.choose_spec (P.exists_effCanonicalRep hw hes p1)).1.1
    have h2 : f p2 ∈ p2.affineSet :=
      (Classical.choose_spec (P.exists_effCanonicalRep hw hes p2)).1.1
    rw [← heq] at h2
    exact PathFrom.eq_of_mem_affineSet h1 h2
  exact Finite.of_injective f hf_inj

private def preDirection {n : ℕ} {Out : Type} (P : LinearBP n Out) (v : Fin P.size) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := { z | ∀ q ∈ P.Pre v, q z = 0 }
  add_mem' hx hy q hq := by simp [hx q hq, hy q hq]
  zero_mem' q _ := by simp
  smul_mem' _ {_} hx q hq := by simp [hx q hq]

private theorem PathFrom.direction_eq_preDirection {n : ℕ} {Out : Type} {P : LinearBP n Out}
    (hfull : P.IsFull) {v : Fin P.size} (p : P.PathFrom P.source v) :
    p.direction = preDirection P v := by
  ext z
  rw [LinearBP.PathFrom.mem_direction]
  change (∀ q ∈ p.queries, q z = 0) ↔ ∀ q ∈ P.Pre v, q z = 0
  constructor
  · intro hz q hq
    rw [← hfull v p, LinearBP.PathFrom.querySpace_eq_span] at hq
    refine Submodule.span_induction (fun q' hq' => hz q' hq') (by simp)
      (fun _ _ _ _ h1 h2 => by simp [h1, h2]) (fun _ _ _ h1 => by simp [h1]) hq
  · intro hz q hq
    apply hz q
    rw [← hfull v p, LinearBP.PathFrom.querySpace_eq_span]
    exact Submodule.subset_span hq

private theorem full_preDirection_finrank {n : ℕ} {Out : Type} {P : LinearBP n Out}
    (hfull : P.IsFull) (hw : P.IsWeaklyReadOnce) {v : Fin P.size} (hreach : P.IsReachable v) :
    Module.finrank (ZMod 2) (preDirection P v) = n - Module.finrank (ZMod 2) (P.Pre v) := by
  obtain ⟨p⟩ := hreach
  have hfr_dir := hw.path_finrank_direction p
  have hfr_qs := hw.path_finrank_querySpace p
  rw [PathFrom.direction_eq_preDirection hfull p] at hfr_dir
  rw [hfull v p] at hfr_qs
  rw [hfr_dir, hfr_qs]

private theorem coset_partition_wrong_card {n k : ℕ}
    {f g : (Fin n → ZMod 2) → ZMod 2}
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) [DecidablePred (· ∈ V)]
    (shift : Fin k → Fin n → ZMod 2)
    (hdisj : ∀ i j : Fin k, i ≠ j → shift i + shift j ∉ V)
    (Q : (Fin n → ZMod 2) → Prop) [DecidablePred Q]
    (hcover : ∀ x, Q x ↔ ∃ i : Fin k, ∃ z ∈ V, x = z + shift i) :
    ((Finset.univ : Finset (Fin k)).sum fun i =>
      (Finset.univ.filter
        (fun z : Fin n → ZMod 2 => z ∈ V ∧ f (z + shift i) ≠ g (z + shift i))).card) =
    (Finset.univ.filter (fun x : Fin n → ZMod 2 => Q x ∧ f x ≠ g x)).card := by
  let S_i : Fin k → Finset (Fin n → ZMod 2) := fun i =>
    (Finset.univ.filter
      (fun z : Fin n → ZMod 2 => z ∈ V ∧ f (z + shift i) ≠ g (z + shift i))).image
      (fun z => z + shift i)
  have hcard_i : ∀ i : Fin k,
      (Finset.univ.filter
        (fun z : Fin n → ZMod 2 => z ∈ V ∧ f (z + shift i) ≠ g (z + shift i))).card =
      (S_i i).card := fun i =>
    (Finset.card_image_of_injective _ fun z1 z2 h => by
      simpa [vec_add_cancel_right] using congrArg (· + shift i) h).symm
  have hdisj_S : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) S_i := by
    intro i _ j _ hij
    change Disjoint (S_i i) (S_i j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hxi
    obtain ⟨z2, hz2, hxeq⟩ := Finset.mem_image.mp hxj
    have hsh : shift i + shift j = z1 + z2 := by
      have h0 := congrArg (· + z1 + shift j) hxeq
      have hL : z2 + shift j + z1 + shift j = z1 + z2 := by
        calc z2 + shift j + z1 + shift j = z1 + z2 + (shift j + shift j) := by abel
          _ = z1 + z2 := by rw [vec_add_self, add_zero]
      have hR : z1 + shift i + z1 + shift j = shift i + shift j := by
        calc z1 + shift i + z1 + shift j = (z1 + z1) + (shift i + shift j) := by abel
          _ = shift i + shift j := by rw [vec_add_self, zero_add]
      rw [hL, hR] at h0; exact h0.symm
    exact hdisj i j hij (hsh ▸ V.add_mem (Finset.mem_filter.mp hz1).2.1
      (Finset.mem_filter.mp hz2).2.1)
  have hunion : (Finset.univ : Finset (Fin k)).biUnion S_i =
      Finset.univ.filter (fun x : Fin n → ZMod 2 => Q x ∧ f x ≠ g x) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S_i, Finset.mem_image,
      Finset.mem_filter, hcover x]
    constructor
    · rintro ⟨i, z, ⟨hzV, hfg⟩, rfl⟩; exact ⟨⟨i, z, hzV, rfl⟩, hfg⟩
    · rintro ⟨⟨i, z, hzV, rfl⟩, hfg⟩; exact ⟨i, z, ⟨hzV, hfg⟩, rfl⟩
  rw [Finset.sum_congr rfl (fun i _ => hcard_i i), ← Finset.card_biUnion hdisj_S, hunion]

/-- **Claim 18 (BP-level)**: at a reachable node `v` of depth `n - d` in a full, weakly read-once,
effectively strongly read-once linear branching program `P` computing `g`, if `k` paths reach `v`,
then the number of inputs passing through `v` on which `f` and `g` disagree is at least
`(k * 2^d / 2) * (1 - √(ε + 1/k))`. -/
theorem claim_18 {n d : ℕ} (hd : d ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    {f g : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsDirectionalAffineExtractor d ε f)
    (P : BoolLinearBP n) (hfull : P.IsFull) (hw : P.IsWeaklyReadOnce)
    (hes : P.IsEffectivelyStronglyReadOnce) (hcomp : P.Computes g)
    (v : Fin P.size) (hreach : P.IsReachable v)
    (hdepth : Module.finrank (ZMod 2) (P.Pre v) = n - d) :
    let := Classical.decPred (fun x : Fin n → ZMod 2 =>
      (∃ p : P.PathFrom P.source v, x ∈ p.affineSet) ∧ f x ≠ g x)
    let k : ℕ := Nat.card (P.PathFrom P.source v)
    ((k : ℝ) * (2 : ℝ) ^ d / 2) * (1 - Real.sqrt (ε + 1 / (k : ℝ))) ≤
      ((Finset.univ.filter (fun x : Fin n → ZMod 2 =>
        (∃ p : P.PathFrom P.source v, x ∈ p.affineSet) ∧ f x ≠ g x)).card : ℝ) := by
  dsimp only
  classical
  have hfin : Finite (P.PathFrom P.source v) := PathFrom.finite_of_weaklyReadOnce_eff hw hes v
  let : Fintype (P.PathFrom P.source v) := Fintype.ofFinite _
  let k : ℕ := Nat.card (P.PathFrom P.source v)
  have hk_card : k = Fintype.card (P.PathFrom P.source v) := Nat.card_eq_fintype_card
  have hk_pos : 1 ≤ k := by
    rw [hk_card]; obtain ⟨p0⟩ := hreach; exact Fintype.card_pos_iff.mpr ⟨p0⟩
  let e : Fin k ≃ P.PathFrom P.source v := (Fintype.equivFinOfCardEq hk_card.symm).symm
  let V : Submodule (ZMod 2) (Fin n → ZMod 2) := preDirection P v
  have hdim : Module.finrank (ZMod 2) V = d := by
    rw [full_preDirection_finrank hfull hw hreach, hdepth]; omega
  let rep : Fin k → Fin n → ZMod 2 :=
    fun i => Classical.choose (P.exists_effCanonicalRep hw hes (e i))
  have hrep_spec : ∀ i : Fin k, P.IsEffCanonicalRep v (e i) (rep i) ∧
      (e i).affineSet = { x | ∃ z ∈ V, x = z + rep i } := fun i => by
    obtain ⟨h1, h2⟩ := Classical.choose_spec (P.exists_effCanonicalRep hw hes (e i))
    refine ⟨h1, ?_⟩
    ext x
    rw [h2]
    simp only [Set.mem_ofPred_eq]
    have hdir : (e i).direction = V := PathFrom.direction_eq_preDirection hfull (e i)
    exact ⟨fun ⟨z, hz, hxz⟩ => ⟨z, hdir ▸ hz, hxz⟩, fun ⟨z, hz, hxz⟩ => ⟨z, hdir.symm ▸ hz, hxz⟩⟩
  have hdisj : ∀ i j : Fin k, i ≠ j → rep i + rep j ∉ V := fun i j hij hmem => by
    have hi_aff : rep i ∈ (e i).affineSet := (hrep_spec i).1.1
    have hj_aff : rep i ∈ (e j).affineSet := by
      rw [(hrep_spec j).2]; exact ⟨rep i + rep j, hmem, (vec_add_cancel_right _ _).symm⟩
    exact hij (e.injective (PathFrom.eq_of_mem_affineSet hi_aff hj_aff))
  have hg_eq : ∀ z : Fin n → ZMod 2, z ∈ V → ∀ i j : Fin k, g (z + rep i) = g (z + rep j) := by
    intro z hz i j
    have hgi : g (z + rep i) = P.evalAt v (z + rep i) := by
      rw [← hcomp _, LinearBP.eval_eq_evalAt,
        LinearBP.PathFrom.evalAt_eq_of_mem_affineSet (e i)
          (by rw [(hrep_spec i).2]; exact ⟨z, hz, rfl⟩)]
    have hgj : g (z + rep j) = P.evalAt v (z + rep j) := by
      rw [← hcomp _, LinearBP.eval_eq_evalAt,
        LinearBP.PathFrom.evalAt_eq_of_mem_affineSet (e j)
          (by rw [(hrep_spec j).2]; exact ⟨z, hz, rfl⟩)]
    rw [hgi, hgj]
    exact P.evalAt_eq_of_effPost_vanish (fun q hq => by
      rw [(hrep_spec i).1.2 q hq, (hrep_spec j).1.2 q hq]) z
  have hbound := claim_18_cosets hk_pos hε hf V hdim rep hdisj hg_eq
  dsimp only at hbound
  have hcard_eq := coset_partition_wrong_card (f := f) (g := g) V rep hdisj
    (fun x => ∃ p : P.PathFrom P.source v, x ∈ p.affineSet) (fun x => by
      constructor
      · rintro ⟨p, hp⟩
        let i := e.symm p
        have hp' : x ∈ (e i).affineSet := by simpa [i] using hp
        rw [(hrep_spec i).2] at hp'
        obtain ⟨z, hzV, rfl⟩ := hp'
        exact ⟨i, z, hzV, rfl⟩
      · rintro ⟨i, z, hzV, rfl⟩
        exact ⟨e i, by rw [(hrep_spec i).2]; exact ⟨z, hzV, rfl⟩⟩)
  have hfilt_eq :
      (@Finset.filter _ (fun x : Fin n → ZMod 2 =>
          (∃ p : P.PathFrom P.source v, x ∈ p.affineSet) ∧ f x ≠ g x)
          (Classical.decPred _) Finset.univ).card =
      (Finset.univ.filter (fun x : Fin n → ZMod 2 =>
          (∃ p : P.PathFrom P.source v, x ∈ p.affineSet) ∧ f x ≠ g x)).card := by
    congr 1; ext x; simp
  have hsum_eq :
      ((Finset.univ : Finset (Fin k)).sum fun i =>
        (@Finset.filter _ (fun z : Fin n → ZMod 2 => z ∈ V ∧ f (z + rep i) ≠ g (z + rep i))
          (by let := Classical.decPred (· ∈ V); infer_instance) Finset.univ).card) =
      ((Finset.univ : Finset (Fin k)).sum fun i =>
        (Finset.univ.filter
          (fun z : Fin n → ZMod 2 => z ∈ V ∧ f (z + rep i) ≠ g (z + rep i))).card) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
  rw [hsum_eq, hcard_eq, ← hfilt_eq] at hbound
  exact hbound

/-! ### Section 3: Frontier Antichain, Sink Splitting, and Theorem 17 -/

private theorem exists_submodule_complement_of_finrank {n d L : ℕ} (hdL : d ≤ L)
    (U : Submodule (ZMod 2) (Fin n → ZMod 2)) (hdimU : Module.finrank (ZMod 2) U = L) :
    ∃ (V W : Submodule (ZMod 2) (Fin n → ZMod 2)),
      Module.finrank (ZMod 2) V = d ∧
      Module.finrank (ZMod 2) W = L - d ∧
      V ⊓ W = ⊥ ∧ V ⊔ W = U := by
  let B : Module.Basis (Fin L) (ZMod 2) U := Module.finBasisOfFinrankEq (ZMod 2) U hdimU
  let b : Fin L → Fin n → ZMod 2 := fun i => (B i : Fin n → ZMod 2)
  have hb_li : LinearIndependent (ZMod 2) b :=
    B.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  let embV : Fin d → Fin L := fun i => ⟨i.1, by omega⟩
  let embW : Fin (L - d) → Fin L := fun j => ⟨d + j.1, by omega⟩
  have hembV : Function.Injective embV := fun _ _ h =>
    Fin.ext (by simpa [embV] using congrArg Fin.val h)
  have hembW : Function.Injective embW := fun _ _ h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp only [embW] at this; omega)
  let V : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range (b ∘ embV))
  let W : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range (b ∘ embW))
  have hdimV : Module.finrank (ZMod 2) V = d := by
    rw [finrank_span_eq_card (hb_li.comp embV hembV), Fintype.card_fin]
  have hdimW : Module.finrank (ZMod 2) W = L - d := by
    rw [finrank_span_eq_card (hb_li.comp embW hembW), Fintype.card_fin]
  have hdisj : V ⊓ W = ⊥ := by
    have hdisj_sets : Disjoint (Set.range embV) (Set.range embW) := by
      rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      have := congrArg Fin.val hj; dsimp only [embV, embW] at this; omega
    have h := hb_li.disjoint_span_image hdisj_sets
    rw [← Set.range_comp, ← Set.range_comp] at h
    exact disjoint_iff.mp h
  have hsup : V ⊔ W = U := by
    apply le_antisymm
    · exact sup_le (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (B (embV i)).2))
        (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (B (embW j)).2))
    · intro x hx
      have hmap : x ∈ (Submodule.span (ZMod 2) (Set.range B)).map U.subtype :=
        ⟨⟨x, hx⟩, by rw [B.span_eq]; trivial, rfl⟩
      rw [Submodule.map_span] at hmap
      have hle : Submodule.span (ZMod 2) (U.subtype '' Set.range B) ≤ V ⊔ W := by
        rw [Submodule.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        by_cases hi : i.1 < d
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩)
        · refine Submodule.mem_sup_right (Submodule.subset_span ⟨⟨i.1 - d, by omega⟩, ?_⟩)
          change b ⟨d + (i.1 - d), _⟩ = b i; congr 1; apply Fin.ext; dsimp only; omega
      exact hle hmap
  exact ⟨V, W, hdimV, hdimW, hdisj, hsup⟩

private theorem claim_18_sink {n d : ℕ} (hd : d ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    {f g : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsDirectionalAffineExtractor d ε f)
    (P : BoolLinearBP n) (hfull : P.IsFull) (hw : P.IsWeaklyReadOnce)
    (hes : P.IsEffectivelyStronglyReadOnce) (hcomp : P.Computes g)
    (v : Fin P.size) (hreach : P.IsReachable v)
    (hdepth : Module.finrank (ZMod 2) (P.Pre v) ≤ n - d)
    {val : ZMod 2} (hsink : P.step v = .sink val) :
    let := Classical.decPred (fun x : Fin n → ZMod 2 =>
      (∃ p : P.PathFrom P.source v, x ∈ p.affineSet) ∧ f x ≠ g x)
    let L : ℕ := Module.finrank (ZMod 2) (P.Pre v)
    let k : ℕ := Nat.card (P.PathFrom P.source v) * 2 ^ (n - L - d)
    ((k : ℝ) * (2 : ℝ) ^ d / 2) * (1 - Real.sqrt (ε + 1 / (k : ℝ))) ≤
      ((Finset.univ.filter (fun x : Fin n → ZMod 2 =>
        (∃ p : P.PathFrom P.source v, x ∈ p.affineSet) ∧ f x ≠ g x)).card : ℝ) := by
  dsimp only
  classical
  let L : ℕ := Module.finrank (ZMod 2) (P.Pre v)
  have hfin : Finite (P.PathFrom P.source v) := PathFrom.finite_of_weaklyReadOnce_eff hw hes v
  let : Fintype (P.PathFrom P.source v) := Fintype.ofFinite _
  let U : Submodule (ZMod 2) (Fin n → ZMod 2) := preDirection P v
  obtain ⟨V, W, hdimV, hdimW, hVW_disj, hVW_sup⟩ :=
    exists_submodule_complement_of_finrank (by omega : d ≤ n - L) U
      (full_preDirection_finrank hfull hw hreach)
  have hW_card : Fintype.card W = 2 ^ (n - L - d) := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
    rwa [ZMod.card, hdimW] at h
  let k : ℕ := Nat.card (P.PathFrom P.source v) * 2 ^ (n - L - d)
  have hk_card : Fintype.card (P.PathFrom P.source v × W) = k := by
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, hW_card]
  have hk_pos : 1 ≤ k := by
    rw [← hk_card]; obtain ⟨p0⟩ := hreach; exact Fintype.card_pos_iff.mpr ⟨(p0, 0)⟩
  let e : Fin k ≃ P.PathFrom P.source v × W := (Fintype.equivFinOfCardEq hk_card).symm
  let pathRep : P.PathFrom P.source v → Fin n → ZMod 2 :=
    fun p => Classical.choose (P.exists_effCanonicalRep hw hes p)
  have hpathRep : ∀ p : P.PathFrom P.source v,
      pathRep p ∈ p.affineSet ∧ p.affineSet = { x | ∃ u ∈ U, x = u + pathRep p } := fun p => by
    obtain ⟨h1, h2⟩ := Classical.choose_spec (P.exists_effCanonicalRep hw hes p)
    refine ⟨h1.1, ?_⟩
    ext x
    rw [h2]
    simp only [Set.mem_ofPred_eq]
    have hdir : p.direction = U := PathFrom.direction_eq_preDirection hfull p
    exact ⟨fun ⟨z, hz, hxz⟩ => ⟨z, hdir ▸ hz, hxz⟩, fun ⟨z, hz, hxz⟩ => ⟨z, hdir.symm ▸ hz, hxz⟩⟩
  let shift : Fin k → Fin n → ZMod 2 := fun i => (e i).2.1 + pathRep (e i).1
  have hV_le_U : V ≤ U := hVW_sup ▸ le_sup_left
  have hW_le_U : W ≤ U := hVW_sup ▸ le_sup_right
  have hdisj : ∀ i j : Fin k, i ≠ j → shift i + shift j ∉ V := fun i j hij hmem => by
    have hrepU : pathRep (e i).1 + pathRep (e j).1 ∈ U := by
      have h1 : shift i + shift j + ((e i).2.1 + (e j).2.1) =
          pathRep (e i).1 + pathRep (e j).1 := by
        dsimp only [shift]
        calc (e i).2.1 + pathRep (e i).1 + ((e j).2.1 + pathRep (e j).1) +
              ((e i).2.1 + (e j).2.1)
            = ((e i).2.1 + (e i).2.1) + ((e j).2.1 + (e j).2.1) +
              (pathRep (e i).1 + pathRep (e j).1) := by abel
          _ = pathRep (e i).1 + pathRep (e j).1 := by
              rw [vec_add_self, vec_add_self, zero_add, zero_add]
      rw [← h1]
      exact U.add_mem (hV_le_U hmem) (U.add_mem (hW_le_U (e i).2.2) (hW_le_U (e j).2.2))
    have hp_eq : (e i).1 = (e j).1 := PathFrom.eq_of_mem_affineSet (hpathRep (e i).1).1 (by
      rw [(hpathRep (e j).1).2]; exact ⟨_, hrepU, (vec_add_cancel_right _ _).symm⟩)
    have hw_in_V : (e i).2.1 + (e j).2.1 ∈ V := by
      have h1 : shift i + shift j = (e i).2.1 + (e j).2.1 := by
        dsimp only [shift]; rw [hp_eq]
        calc (e i).2.1 + pathRep (e j).1 + ((e j).2.1 + pathRep (e j).1)
            = (e i).2.1 + (e j).2.1 + (pathRep (e j).1 + pathRep (e j).1) := by abel
          _ = (e i).2.1 + (e j).2.1 := by rw [vec_add_self, add_zero]
      rwa [← h1]
    have hw0 : (e i).2.1 + (e j).2.1 = 0 := by
      have : (e i).2.1 + (e j).2.1 ∈ V ⊓ W := ⟨hw_in_V, W.add_mem (e i).2.2 (e j).2.2⟩
      rwa [hVW_disj, Submodule.mem_bot] at this
    exact hij (e.injective (Prod.ext hp_eq (Subtype.ext ((vec_add_eq_zero_iff _ _).mp hw0))))
  have hmem_aff : ∀ z ∈ V, ∀ i : Fin k, z + shift i ∈ (e i).1.affineSet := fun z hz i => by
    rw [(hpathRep (e i).1).2]
    exact ⟨z + (e i).2.1, U.add_mem (hV_le_U hz) (hW_le_U (e i).2.2), by dsimp only [shift]; abel⟩
  have hg_eq : ∀ z ∈ V, ∀ i j : Fin k, g (z + shift i) = g (z + shift j) := fun z hz i j => by
    have hval : ∀ t : Fin k, g (z + shift t) = val := fun t => by
      rw [← hcomp _, LinearBP.eval_eq_evalAt,
        LinearBP.PathFrom.evalAt_eq_of_mem_affineSet (e t).1 (hmem_aff z hz t),
        P.evalAt_sink hsink]
    rw [hval i, hval j]
  have hbound := claim_18_cosets hk_pos hε hf V hdimV shift hdisj hg_eq
  dsimp only at hbound
  have hcard_eq := coset_partition_wrong_card (f := f) (g := g) V shift hdisj
    (fun x => ∃ p : P.PathFrom P.source v, x ∈ p.affineSet) (fun x => by
      constructor
      · rintro ⟨p, hp⟩
        rw [(hpathRep p).2] at hp; obtain ⟨u, huU, rfl⟩ := hp
        obtain ⟨z, hzV, w, hwW, rfl⟩ := Submodule.mem_sup.mp (hVW_sup.symm ▸ huU)
        let i := e.symm (p, ⟨w, hwW⟩)
        refine ⟨i, z, hzV, ?_⟩
        dsimp only [shift]; rw [e.apply_symm_apply]; abel
      · rintro ⟨i, z, hzV, rfl⟩; exact ⟨(e i).1, hmem_aff z hzV i⟩)
  have hsum_eq :
      ((Finset.univ : Finset (Fin k)).sum fun i =>
        (@Finset.filter _ (fun z : Fin n → ZMod 2 => z ∈ V ∧ f (z + shift i) ≠ g (z + shift i))
          (by let := Classical.decPred (· ∈ V); infer_instance) Finset.univ).card) =
      ((Finset.univ : Finset (Fin k)).sum fun i =>
        (Finset.univ.filter
          (fun z : Fin n → ZMod 2 => z ∈ V ∧ f (z + shift i) ≠ g (z + shift i))).card) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
  have hfilt_eq :
      (@Finset.filter _ (fun x : Fin n → ZMod 2 =>
          (∃ p : P.PathFrom P.source v, x ∈ p.affineSet) ∧ f x ≠ g x)
          (Classical.decPred _) Finset.univ).card =
      (Finset.univ.filter (fun x : Fin n → ZMod 2 =>
          (∃ p : P.PathFrom P.source v, x ∈ p.affineSet) ∧ f x ≠ g x)).card := by
    congr 1; ext x; simp
  rw [hsum_eq, hcard_eq, ← hfilt_eq] at hbound
  exact hbound

private theorem frontier_hit_exists {n D : ℕ} {Out : Type} {P : LinearBP n Out}
    (hfull : P.IsFull) (hw : P.IsWeaklyReadOnce) (x : Fin n → ZMod 2) :
    ∀ (u : Fin P.size) (p0 : P.PathFrom P.source u),
      x ∈ p0.affineSet → p0.length ≤ D →
      ∃ (v : Fin P.size) (p : P.PathFrom P.source v),
        x ∈ p.affineSet ∧
        (Module.finrank (ZMod 2) (P.Pre v) = D ∨
          (Module.finrank (ZMod 2) (P.Pre v) < D ∧ ∃ val, P.step v = .sink val)) := by
  intro u
  induction hr : P.rank u using Nat.strong_induction_on generalizing u with
  | _ r ih =>
    intro p0 hx0 hlen
    have hfr : Module.finrank (ZMod 2) (P.Pre u) = p0.length := by
      rw [← hfull u p0, hw.path_finrank_querySpace p0]
    by_cases hEq : p0.length = D
    · exact ⟨u, p0, hx0, Or.inl (hfr.trans hEq)⟩
    · have hlt : p0.length < D := lt_of_le_of_ne hlen hEq
      match hs : P.step u with
      | .sink val => exact ⟨u, p0, hx0, Or.inr ⟨hfr.symm ▸ hlt, val, hs⟩⟩
      | .query q c0 c1 =>
        let b : ZMod 2 := q x
        let w : Fin P.size := if b = 0 then c0 else c1
        let step1 : P.PathFrom u w := .step q c0 c1 b hs rfl (.nil w)
        let p1 : P.PathFrom P.source w := p0.append step1
        have hx1 : x ∈ p1.affineSet := fun qa hqa => by
          rw [LinearBP.PathFrom.answers_append] at hqa
          rcases List.mem_append.mp hqa with hqa0 | hqa1
          · exact (LinearBP.PathFrom.mem_affineSet p0 x).mp hx0 qa hqa0
          · have hstep_ans : step1.answers = [(q, b)] := by
              change (LinearBP.PathFrom.step q c0 c1 b hs rfl (.nil w)).answers = [(q, b)]
              rw [LinearBP.PathFrom.answers_step, LinearBP.PathFrom.answers_nil]
            rw [hstep_ans, List.mem_singleton] at hqa1
            rw [hqa1]
        have hlen1 : p1.length ≤ D := by
          have hstep_len : step1.length = 1 := by
            change (LinearBP.PathFrom.step q c0 c1 b hs rfl (.nil w)).length = 1
            rw [LinearBP.PathFrom.length_step, LinearBP.PathFrom.length_nil]
          have : p1.length = p0.length + 1 := by
            rw [LinearBP.PathFrom.length_append, hstep_len]
          omega
        have hrw : P.rank w < r := by
          rw [← hr]; dsimp only [w]; split_ifs
          · exact P.rank_lt_zero u q c0 c1 hs
          · exact P.rank_lt_one u q c0 c1 hs
        exact ih (P.rank w) hrw w rfl p1 hx1 hlen1

private theorem passesThrough_card_eq {n : ℕ} {Out : Type} {P : LinearBP n Out}
    (hfull : P.IsFull) (hw : P.IsWeaklyReadOnce) (hes : P.IsEffectivelyStronglyReadOnce)
    (v : Fin P.size) (hreach : P.IsReachable v)
    [DecidablePred (fun x : Fin n → ZMod 2 => ∃ p : P.PathFrom P.source v, x ∈ p.affineSet)] :
    (Finset.univ.filter (fun x : Fin n → ZMod 2 =>
      ∃ p : P.PathFrom P.source v, x ∈ p.affineSet)).card =
    Nat.card (P.PathFrom P.source v) * 2 ^ (n - Module.finrank (ZMod 2) (P.Pre v)) := by
  classical
  have hfin : Finite (P.PathFrom P.source v) := PathFrom.finite_of_weaklyReadOnce_eff hw hes v
  let : Fintype (P.PathFrom P.source v) := Fintype.ofFinite _
  let U : Submodule (ZMod 2) (Fin n → ZMod 2) := preDirection P v
  have hU_card : (Finset.univ.filter (fun z : Fin n → ZMod 2 => z ∈ U)).card =
      2 ^ (n - Module.finrank (ZMod 2) (P.Pre v)) := by
    rw [card_filter_submodule U, full_preDirection_finrank hfull hw hreach]
  let S_p : P.PathFrom P.source v → Finset (Fin n → ZMod 2) := fun p =>
    Finset.univ.filter (fun x => x ∈ p.affineSet)
  have hcard_p : ∀ p : P.PathFrom P.source v,
      (S_p p).card = 2 ^ (n - Module.finrank (ZMod 2) (P.Pre v)) := fun p => by
    obtain ⟨b, _, hb_eq⟩ := P.exists_effCanonicalRep hw hes p
    rw [PathFrom.direction_eq_preDirection hfull p] at hb_eq
    have hbij : (Finset.univ.filter (fun z : Fin n → ZMod 2 => z ∈ U)).card = (S_p p).card := by
      refine Finset.card_nbij (fun z => z + b) ?_ ?_ ?_
      · intro z hz
        have hzU : z ∈ U := (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hb_eq]; exact ⟨z, hzU, rfl⟩
      · intro z1 _ z2 _ h; simpa [vec_add_cancel_right] using congrArg (· + b) h
      · intro x hx
        have hxp : x ∈ p.affineSet := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        rw [hb_eq] at hxp
        obtain ⟨z, hzU, rfl⟩ := hxp
        exact ⟨z, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzU⟩), rfl⟩
    rw [← hbij, hU_card]
  have hdisj_p : Set.PairwiseDisjoint (Finset.univ : Finset (P.PathFrom P.source v)) S_p := by
    intro p1 _ p2 _ hne
    change Disjoint (S_p p1) (S_p p2)
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hne (PathFrom.eq_of_mem_affineSet (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
  have hcard_union :
      (Finset.univ.filter (fun x : Fin n → ZMod 2 =>
        ∃ p : P.PathFrom P.source v, x ∈ p.affineSet)).card =
      ((Finset.univ : Finset (P.PathFrom P.source v)).biUnion S_p).card := by
    congr 1; ext x; simp [S_p]
  rw [hcard_union, Finset.card_biUnion hdisj_p, Finset.sum_congr rfl (fun p _ => hcard_p p),
    Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]

private theorem tangent_sqrt_sum_le {α : Type*} (A : Finset α) (hA : A.Nonempty)
    {ε S : ℝ} (hε : 0 < ε) (hS : 0 < S) (k : α → ℝ)
    (hk_nonneg : ∀ v ∈ A, 0 ≤ k v) (hk_sum : ∑ v ∈ A, k v = S) :
    ∑ v ∈ A, Real.sqrt (ε * (k v) ^ 2 + k v) ≤
      Real.sqrt (ε * S ^ 2 + (A.card : ℝ) * S) := by
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  let t0 : ℝ := S / (A.card : ℝ)
  have ht0_pos : 0 < t0 := div_pos hS hA_pos
  have hrad0_pos : 0 < ε * t0 ^ 2 + t0 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hε) (sq_nonneg t0)) ht0_pos
  have hsq0_pos : 0 < Real.sqrt (ε * t0 ^ 2 + t0) := Real.sqrt_pos.mpr hrad0_pos
  have h2sq0_pos : 0 < 2 * Real.sqrt (ε * t0 ^ 2 + t0) := mul_pos (by norm_num) hsq0_pos
  have hS_eq : S = (A.card : ℝ) * t0 := (mul_div_cancel₀ S (ne_of_gt hA_pos)).symm
  have hpt : ∀ v ∈ A,
      Real.sqrt (ε * (k v) ^ 2 + k v) ≤
        ((2 * ε * t0 + 1) * k v + t0) / (2 * Real.sqrt (ε * t0 ^ 2 + t0)) := fun v hv => by
    have hkv := hk_nonneg v hv
    have hrad_nonneg : 0 ≤ ε * (k v) ^ 2 + k v :=
      add_nonneg (mul_nonneg (le_of_lt hε) (sq_nonneg _)) hkv
    rw [le_div_iff₀ h2sq0_pos]
    have hR_nonneg : 0 ≤ (2 * ε * t0 + 1) * k v + t0 :=
      add_nonneg (mul_nonneg (by nlinarith) hkv) (le_of_lt ht0_pos)
    have hsq_le : (Real.sqrt (ε * (k v) ^ 2 + k v) * (2 * Real.sqrt (ε * t0 ^ 2 + t0))) ^ 2 ≤
        ((2 * ε * t0 + 1) * k v + t0) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hrad_nonneg, Real.sq_sqrt (le_of_lt hrad0_pos)]
      nlinarith [sq_nonneg (k v - t0)]
    nlinarith [sq_nonneg (Real.sqrt (ε * (k v) ^ 2 + k v) * (2 * Real.sqrt (ε * t0 ^ 2 + t0)) -
      ((2 * ε * t0 + 1) * k v + t0))]
  calc ∑ v ∈ A, Real.sqrt (ε * (k v) ^ 2 + k v)
      ≤ ∑ v ∈ A, ((2 * ε * t0 + 1) * k v + t0) / (2 * Real.sqrt (ε * t0 ^ 2 + t0)) :=
        Finset.sum_le_sum hpt
    _ = ((2 * ε * t0 + 1) * S + (A.card : ℝ) * t0) / (2 * Real.sqrt (ε * t0 ^ 2 + t0)) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hk_sum,
          Finset.sum_const, nsmul_eq_mul]
    _ = (A.card : ℝ) * Real.sqrt (ε * t0 ^ 2 + t0) := by
        rw [div_eq_iff (ne_of_gt h2sq0_pos)]
        have hsq := Real.mul_self_sqrt (le_of_lt hrad0_pos)
        rw [hS_eq]
        calc (2 * ε * t0 + 1) * ((A.card : ℝ) * t0) + (A.card : ℝ) * t0
            = 2 * (A.card : ℝ) * (ε * t0 ^ 2 + t0) := by ring
          _ = 2 * (A.card : ℝ) * (Real.sqrt (ε * t0 ^ 2 + t0) * Real.sqrt (ε * t0 ^ 2 + t0)) := by
              rw [hsq]
          _ = (A.card : ℝ) * Real.sqrt (ε * t0 ^ 2 + t0) * (2 * Real.sqrt (ε * t0 ^ 2 + t0)) := by
              ring
    _ = Real.sqrt (ε * S ^ 2 + (A.card : ℝ) * S) := by
        calc (A.card : ℝ) * Real.sqrt (ε * t0 ^ 2 + t0)
            = Real.sqrt ((A.card : ℝ) ^ 2) * Real.sqrt (ε * t0 ^ 2 + t0) := by
                rw [Real.sqrt_sq (le_of_lt hA_pos)]
          _ = Real.sqrt ((A.card : ℝ) ^ 2 * (ε * t0 ^ 2 + t0)) :=
                (Real.sqrt_mul (sq_nonneg (A.card : ℝ)) _).symm
          _ = Real.sqrt (ε * S ^ 2 + (A.card : ℝ) * S) := by
                congr 1; rw [hS_eq]; ring

/-- **Theorem 17**: if `f : 𝔽₂ⁿ → 𝔽₂` is a directional affine extractor for dimension `d` with
bias `ε < 1/2`, then for every Boolean function `g : 𝔽₂ⁿ → 𝔽₂` computed by a strongly read-once
linear branching program `P` of size at most `ε * 2^(n - d - 1)`,
`relDist f g ≥ (1 - √(2ε)) / 2`. -/
theorem theorem_17 {n d : ℕ} {ε : ℝ}
    {f g : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsDirectionalAffineExtractor d ε f)
    (hε : ε < 1 / 2)
    (P : BoolLinearBP n) (hsro : P.IsStronglyReadOnce) (hcomp : P.Computes g)
    (hsize : (P.size : ℝ) ≤ ε * (2 : ℝ) ^ ((n : ℤ) - (d : ℤ) - 1)) :
    (1 - Real.sqrt (2 * ε)) / 2 ≤ relDist f g := by
  classical
  have hPsize_real : (1 : ℝ) ≤ (P.size : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ P.source))
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℤ) - (d : ℤ) - 1) := by positivity
  have hε_pos : 0 < ε := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hpow_pos)]
  have hd_le_n : d ≤ n := by
    by_contra hgt; push Not at hgt
    have hpow_le : (2 : ℝ) ^ ((n : ℤ) - (d : ℤ) - 1) ≤ (2 : ℝ) ^ (0 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    rw [zpow_zero] at hpow_le; nlinarith
  have h2P_le : 2 * (P.size : ℝ) ≤ ε * (2 : ℝ) ^ (n - d) := by
    have h2 : 2 * (ε * (2 : ℝ) ^ ((n : ℤ) - (d : ℤ) - 1)) = ε * (2 : ℝ) ^ (n - d) := by
      have hexp : ((n - d : ℕ) : ℤ) = (1 : ℤ) + ((n : ℤ) - (d : ℤ) - 1) := by omega
      calc 2 * (ε * (2 : ℝ) ^ ((n : ℤ) - (d : ℤ) - 1))
          = ε * ((2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ ((n : ℤ) - (d : ℤ) - 1)) := by rw [zpow_one]; ring
        _ = ε * (2 : ℝ) ^ ((1 : ℤ) + ((n : ℤ) - (d : ℤ) - 1)) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        _ = ε * (2 : ℝ) ^ (n - d) := by rw [← hexp, zpow_natCast]
    linarith
  obtain ⟨P', hev, hfull, hw, hes, _, hant⟩ := lemma_16_stronglyReadOnce_effective P hsro
  have hcomp' : P'.Computes g := fun x => (hev x).trans (hcomp x)
  let D : ℕ := n - d
  let A : Finset (Fin P'.size) :=
    Finset.univ.filter (fun v : Fin P'.size =>
      P'.IsReachable v ∧
      (Module.finrank (ZMod 2) (P'.Pre v) = D ∨
        (Module.finrank (ZMod 2) (P'.Pre v) < D ∧ ∃ val, P'.step v = .sink val)))
  have hA_anti : P'.IsAntichain A := by
    intro u hu v hv huv ⟨p2⟩
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    obtain ⟨p1⟩ := hu'.1
    have hp2_pos : 1 ≤ p2.length := by
      cases p2 with | nil _ => exact absurd rfl huv | step _ _ _ _ _ _ _ => simp
    have hu_not_sink : ¬ ∃ val, P'.step u = .sink val := by
      rintro ⟨val, hsink⟩
      cases p2 with | nil _ => exact huv rfl | step _ _ _ _ hs _ _ => rw [hsink] at hs; cases hs
    have hu_depth : Module.finrank (ZMod 2) (P'.Pre u) = D :=
      hu'.2.elim id (fun ⟨_, hs⟩ => absurd hs hu_not_sink)
    have hv_depth_le : Module.finrank (ZMod 2) (P'.Pre v) ≤ D := by
      rcases hv'.2 with h | ⟨h, _⟩ <;> omega
    have hp1_len : p1.length = D := by rw [← hw.path_finrank_querySpace p1, hfull u p1, hu_depth]
    have hp12_len : Module.finrank (ZMod 2) (P'.Pre v) = p1.length + p2.length := by
      rw [← hfull v (p1.append p2), hw.path_finrank_querySpace (p1.append p2),
        LinearBP.PathFrom.length_append]
    omega
  have huniq : ∀ x : Fin n → ZMod 2,
      ∃! v : Fin P'.size, v ∈ A ∧ ∃ p : P'.PathFrom P'.source v, x ∈ p.affineSet := fun x => by
    obtain ⟨v, p, hxp, hcond⟩ := frontier_hit_exists (D := D) hfull hw x P'.source
      (.nil P'.source) (by simp) (by simp)
    refine ⟨v, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨p⟩, hcond⟩, p, hxp⟩, ?_⟩
    rintro v' ⟨hv'A, p', hxp'⟩
    rcases PathFrom.reachable_or_of_mem_affineSet hxp' hxp with h1 | h2
    · by_contra hne; exact hA_anti v' hv'A v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨p⟩,
      hcond⟩) hne h1
    · by_contra hne; exact hA_anti v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨p⟩,
      hcond⟩) v' hv'A (Ne.symm hne) h2
  have hA_nonempty : A.Nonempty := let ⟨v, ⟨hvA, _⟩, _⟩ := huniq 0; ⟨v, hvA⟩
  let kv : Fin P'.size → ℕ := fun v =>
    Nat.card (P'.PathFrom P'.source v) * 2 ^ (n - Module.finrank (ZMod 2) (P'.Pre v) - d)
  let passSet : Fin P'.size → Finset (Fin n → ZMod 2) := fun v =>
    Finset.univ.filter (fun x : Fin n → ZMod 2 => ∃ p : P'.PathFrom P'.source v, x ∈ p.affineSet)
  let wrongSet : Fin P'.size → Finset (Fin n → ZMod 2) := fun v =>
    Finset.univ.filter (fun x : Fin n → ZMod 2 =>
      (∃ p : P'.PathFrom P'.source v, x ∈ p.affineSet) ∧ f x ≠ g x)
  have hkv_sum : ∑ v ∈ A, kv v = 2 ^ D := by
    have hpass_disj : Set.PairwiseDisjoint (A : Set (Fin P'.size)) passSet := by
      intro u hu v hv huv; change Disjoint (passSet u) (passSet v); rw [Finset.disjoint_left]
      intro x hxu hxv
      exact huv ((huniq x).unique ⟨hu, (Finset.mem_filter.mp hxu).2⟩ ⟨hv,
        (Finset.mem_filter.mp hxv).2⟩)
    have hpass_union : A.biUnion passSet = Finset.univ := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, passSet, Finset.mem_filter,
        true_and]
      obtain ⟨v, hv, _⟩ := huniq x; exact ⟨v, hv⟩
    have htotal : (∑ v ∈ A, (passSet v).card) = 2 ^ n := by
      rw [← Finset.card_biUnion hpass_disj, hpass_union, Finset.card_univ, Fintype.card_fun,
        ZMod.card, Fintype.card_fin]
    have hpass_card : ∀ v ∈ A, (passSet v).card = kv v * 2 ^ d := fun v hv => by
      have hv' := (Finset.mem_filter.mp hv).2
      have hL_le : Module.finrank (ZMod 2) (P'.Pre v) ≤ n - d := by
        rcases hv'.2 with h | ⟨h, _⟩ <;> omega
      rw [passesThrough_card_eq hfull hw hes v hv'.1]
      dsimp only [kv]; rw [mul_assoc, ← pow_add]; congr 2; omega
    have hmul : (∑ v ∈ A, kv v) * 2 ^ d = 2 ^ D * 2 ^ d := by
      rw [Finset.sum_mul, ← Finset.sum_congr rfl hpass_card, htotal, ← pow_add]; congr 1; omega
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ d) hmul
  have hwrong_sum :
      (Finset.univ.filter (fun x : Fin n → ZMod 2 => f x ≠ g x)).card =
      ∑ v ∈ A, (wrongSet v).card := by
    have hwrong_disj : Set.PairwiseDisjoint (A : Set (Fin P'.size)) wrongSet := by
      intro u hu v hv huv; change Disjoint (wrongSet u) (wrongSet v); rw [Finset.disjoint_left]
      intro x hxu hxv
      exact huv ((huniq x).unique ⟨hu, (Finset.mem_filter.mp hxu).2.1⟩ ⟨hv,
        (Finset.mem_filter.mp hxv).2.1⟩)
    have hwrong_union : A.biUnion wrongSet =
        Finset.univ.filter (fun x : Fin n → ZMod 2 => f x ≠ g x) := by
      ext x; simp only [Finset.mem_biUnion, wrongSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, _, _, hfg⟩; exact hfg
      · intro hfg; obtain ⟨v, ⟨hvA, hp⟩, _⟩ := huniq x; exact ⟨v, hvA, hp, hfg⟩
    rw [← hwrong_union, Finset.card_biUnion hwrong_disj]
  have hnode_bound : ∀ v ∈ A,
      ((2 : ℝ) ^ d / 2) * ((kv v : ℝ) - Real.sqrt (ε * (kv v : ℝ) ^ 2 + (kv v : ℝ))) ≤
        ((wrongSet v).card : ℝ) := fun v hv => by
    have hv' := (Finset.mem_filter.mp hv).2
    have hfin : Finite (P'.PathFrom P'.source v) := PathFrom.finite_of_weaklyReadOnce_eff hw hes v
    let : Fintype (P'.PathFrom P'.source v) := Fintype.ofFinite _
    have hkv_pos : 1 ≤ kv v := by
      dsimp only [kv]; obtain ⟨p0⟩ := hv'.1
      have h1 : 1 ≤ Nat.card (P'.PathFrom P'.source v) := by
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨p0⟩
      exact Nat.mul_pos h1 (by positivity)
    have hkv_rpos : (0 : ℝ) < (kv v : ℝ) := by exact_mod_cast hkv_pos
    have hsqrt_eq :
        ((kv v : ℝ) * (2 : ℝ) ^ d / 2) * (1 - Real.sqrt (ε + 1 / (kv v : ℝ))) =
        ((2 : ℝ) ^ d / 2) * ((kv v : ℝ) - Real.sqrt (ε * (kv v : ℝ) ^ 2 + (kv v : ℝ))) := by
      have h1 : (kv v : ℝ) * Real.sqrt (ε + 1 / (kv v : ℝ)) =
          Real.sqrt (ε * (kv v : ℝ) ^ 2 + (kv v : ℝ)) := by
        calc (kv v : ℝ) * Real.sqrt (ε + 1 / (kv v : ℝ))
            = Real.sqrt ((kv v : ℝ) ^ 2) * Real.sqrt (ε + 1 / (kv v : ℝ)) := by
                rw [Real.sqrt_sq (le_of_lt hkv_rpos)]
          _ = Real.sqrt ((kv v : ℝ) ^ 2 * (ε + 1 / (kv v : ℝ))) :=
                (Real.sqrt_mul (sq_nonneg (kv v : ℝ)) _).symm
          _ = Real.sqrt (ε * (kv v : ℝ) ^ 2 + (kv v : ℝ)) := by
                congr 1
                have hk_ne : (kv v : ℝ) ≠ 0 := ne_of_gt hkv_rpos
                field_simp
      calc ((kv v : ℝ) * (2 : ℝ) ^ d / 2) * (1 - Real.sqrt (ε + 1 / (kv v : ℝ)))
          = ((2 : ℝ) ^ d / 2) * ((kv v : ℝ) - (kv v : ℝ) * Real.sqrt (ε + 1 / (kv v : ℝ))) := by
              ring
        _ = ((2 : ℝ) ^ d / 2) * ((kv v : ℝ) - Real.sqrt (ε * (kv v : ℝ) ^ 2 + (kv v : ℝ))) := by
              rw [h1]
    rw [← hsqrt_eq]
    have hfilt : (wrongSet v).card = (@Finset.filter _ (fun x : Fin n → ZMod 2 =>
        (∃ p : P'.PathFrom P'.source v, x ∈ p.affineSet) ∧ f x ≠ g x)
        (Classical.decPred _) Finset.univ).card := by
      congr 1; ext x; simp [wrongSet]
    rcases hv'.2 with hdep | ⟨hdep, val, hsink⟩
    · have hkv_eq : kv v = Nat.card (P'.PathFrom P'.source v) := by
        dsimp only [kv]; rw [hdep, show n - D - d = 0 by omega, pow_zero, mul_one]
      rw [hkv_eq, hfilt]
      exact claim_18 hd_le_n (le_of_lt hε_pos) hf P' hfull hw hes hcomp' v hv'.1 hdep
    · rw [hfilt]
      exact claim_18_sink hd_le_n (le_of_lt hε_pos) hf P' hfull hw hes hcomp' v hv'.1
        (le_of_lt hdep) hsink
  have hkv_sum_real : ∑ v ∈ A, (kv v : ℝ) = (2 : ℝ) ^ D := by
    have : ((∑ v ∈ A, kv v : ℕ) : ℝ) = ((2 ^ D : ℕ) : ℝ) := by exact_mod_cast hkv_sum
    simpa using this
  have hsum_wrong :
      ((2 : ℝ) ^ d / 2) *
          ((2 : ℝ) ^ D - ∑ v ∈ A, Real.sqrt (ε * (kv v : ℝ) ^ 2 + (kv v : ℝ))) ≤
        ((Finset.univ.filter (fun x : Fin n → ZMod 2 => f x ≠ g x)).card : ℝ) := by
    have h1 := Finset.sum_le_sum hnode_bound
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hkv_sum_real] at h1
    have hwrong_sum_real : ∑ v ∈ A, ((wrongSet v).card : ℝ) =
        ((Finset.univ.filter (fun x : Fin n → ZMod 2 => f x ≠ g x)).card : ℝ) := by
      rw [hwrong_sum]; simp
    rwa [hwrong_sum_real] at h1
  have hsqrt_sum :
      ∑ v ∈ A, Real.sqrt (ε * (kv v : ℝ) ^ 2 + (kv v : ℝ)) ≤
        Real.sqrt (2 * ε) * (2 : ℝ) ^ D := by
    have htan := tangent_sqrt_sum_le A hA_nonempty hε_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ D)
      (fun v => (kv v : ℝ)) (fun v _ => Nat.cast_nonneg _) hkv_sum_real
    have hA_le_eps : (A.card : ℝ) ≤ ε * (2 : ℝ) ^ D :=
      (by exact_mod_cast hant A hA_anti : (A.card : ℝ) ≤ 2 * (P.size : ℝ)).trans h2P_le
    have hrad_le : ε * ((2 : ℝ) ^ D) ^ 2 + (A.card : ℝ) * (2 : ℝ) ^ D ≤
        (2 * ε) * ((2 : ℝ) ^ D) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hA_le_eps (show (0 : ℝ) ≤ (2 : ℝ) ^ D by positivity)]
    calc ∑ v ∈ A, Real.sqrt (ε * (kv v : ℝ) ^ 2 + (kv v : ℝ))
        ≤ Real.sqrt (ε * ((2 : ℝ) ^ D) ^ 2 + (A.card : ℝ) * (2 : ℝ) ^ D) := htan
      _ ≤ Real.sqrt ((2 * ε) * ((2 : ℝ) ^ D) ^ 2) := Real.sqrt_le_sqrt hrad_le
      _ = Real.sqrt (2 * ε) * (2 : ℝ) ^ D := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [relDist_eq, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
  have hpow_mul : (2 : ℝ) ^ d * (2 : ℝ) ^ D = (2 : ℝ) ^ n := by rw [← pow_add]; congr 1; omega
  have hfinal : ((1 - Real.sqrt (2 * ε)) / 2) * (2 : ℝ) ^ n ≤
      ((2 : ℝ) ^ d / 2) *
        ((2 : ℝ) ^ D - ∑ v ∈ A, Real.sqrt (ε * (kv v : ℝ) ^ 2 + (kv v : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left
      (show (2 : ℝ) ^ D - Real.sqrt (2 * ε) * (2 : ℝ) ^ D ≤
        (2 : ℝ) ^ D - ∑ v ∈ A, Real.sqrt (ε * (kv v : ℝ) ^ 2 + (kv v : ℝ)) by linarith)
      (show (0 : ℝ) ≤ (2 : ℝ) ^ d / 2 by positivity)
    have hL : ((2 : ℝ) ^ d / 2) * ((2 : ℝ) ^ D - Real.sqrt (2 * ε) * (2 : ℝ) ^ D) =
        ((1 - Real.sqrt (2 * ε)) / 2) * (2 : ℝ) ^ n := by
      calc ((2 : ℝ) ^ d / 2) * ((2 : ℝ) ^ D - Real.sqrt (2 * ε) * (2 : ℝ) ^ D)
          = ((1 - Real.sqrt (2 * ε)) / 2) * ((2 : ℝ) ^ d * (2 : ℝ) ^ D) := by ring
        _ = ((1 - Real.sqrt (2 * ε)) / 2) * (2 : ℝ) ^ n := by rw [hpow_mul]
    linarith
  exact hfinal.trans hsum_wrong

/-! ### Section 4: Corollary 19 (Quantitative and Asymptotic Forms) -/

private theorem sqrt_two_mul_zpow_div_two (c : ℕ) :
    (1 - Real.sqrt (2 * (2 : ℝ) ^ (-(c : ℤ)))) / 2 =
      1 / 2 - (2 : ℝ) ^ (-((c : ℝ) + 1) / 2) := by
  suffices h : Real.sqrt (2 * (2 : ℝ) ^ (-(c : ℤ))) / 2 = (2 : ℝ) ^ (-((c : ℝ) + 1) / 2) by
    linarith
  have hL_nonneg : 0 ≤ Real.sqrt (2 * (2 : ℝ) ^ (-(c : ℤ))) / 2 := by positivity
  have hR_nonneg : 0 ≤ (2 : ℝ) ^ (-((c : ℝ) + 1) / 2) := by positivity
  have hsq : (Real.sqrt (2 * (2 : ℝ) ^ (-(c : ℤ))) / 2) ^ 2 =
      ((2 : ℝ) ^ (-((c : ℝ) + 1) / 2)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    have hL : 2 * (2 : ℝ) ^ (-(c : ℤ)) / 2 ^ 2 = (2 : ℝ) ^ (-((c : ℝ) + 1)) := by
      have h1 : 2 * (2 : ℝ) ^ (-(c : ℤ)) / 2 ^ 2 = (2 : ℝ) ^ (-(c : ℤ) - 1) := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
      rw [h1, ← Real.rpow_intCast]; congr 1; push_cast; ring
    have hR : ((2 : ℝ) ^ (-((c : ℝ) + 1) / 2)) ^ 2 = (2 : ℝ) ^ (-((c : ℝ) + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    rw [hL, hR]
  nlinarith [sq_nonneg (Real.sqrt (2 * (2 : ℝ) ^ (-(c : ℤ))) / 2 - (2 : ℝ) ^ (-((c : ℝ) + 1) / 2))]

/-- **Corollary 19 (Quantitative form)**: for `c ≥ 2` and any `𝔽₂`-linear isomorphism
`φ : 𝔽₂ᵏ ≃ₗ K` onto a finite field `K`, every Boolean function `g` on `3k` variables computed by a
strongly read-once linear branching program of size at most `2^(k - 2c - 1)` has relative distance
at least `(1 - √(2 · 2⁻ᶜ)) / 2` from `traceTrilinear φ`. -/
theorem corollary_19 {k c : ℕ} (hc : 2 ≤ c)
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (φ : (Fin k → ZMod 2) ≃ₗ[ZMod 2] K)
    {g : (Fin (3 * k) → ZMod 2) → ZMod 2}
    (P : BoolLinearBP (3 * k)) (hsro : P.IsStronglyReadOnce) (hcomp : P.Computes g)
    (hsize : (P.size : ℝ) ≤ (2 : ℝ) ^ ((k : ℤ) - 2 * (c : ℤ) - 1)) :
    (1 - Real.sqrt (2 * (2 : ℝ) ^ (-(c : ℤ)))) / 2 ≤ relDist (traceTrilinear φ) g := by
  have hε : (2 : ℝ) ^ (-(c : ℤ)) < 1 / 2 :=
    (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(c : ℤ) ≤ -2)).trans_lt
      (by norm_num)
  have hsize' : (P.size : ℝ) ≤
      (2 : ℝ) ^ (-(c : ℤ)) * (2 : ℝ) ^ (((3 * k : ℕ) : ℤ) - ((2 * k + c : ℕ) : ℤ) - 1) := by
    have heq : (2 : ℝ) ^ (-(c : ℤ)) *
        (2 : ℝ) ^ (((3 * k : ℕ) : ℤ) - ((2 * k + c : ℕ) : ℤ) - 1) =
        (2 : ℝ) ^ ((k : ℤ) - 2 * (c : ℤ) - 1) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
    rwa [heq]
  exact theorem_17 (theorem_15_extractor (c := c) φ) hε P hsro hcomp hsize'

/-- **Corollary 19 (Real-power form)**: equivalent statement of `corollary_19` with error term
`2^(-(c + 1)/2)`. -/
theorem corollary_19_rpow {k c : ℕ} (hc : 2 ≤ c)
    {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    (φ : (Fin k → ZMod 2) ≃ₗ[ZMod 2] K)
    {g : (Fin (3 * k) → ZMod 2) → ZMod 2}
    (P : BoolLinearBP (3 * k)) (hsro : P.IsStronglyReadOnce) (hcomp : P.Computes g)
    (hsize : (P.size : ℝ) ≤ (2 : ℝ) ^ ((k : ℤ) - 2 * (c : ℤ) - 1)) :
    1 / 2 - (2 : ℝ) ^ (-((c : ℝ) + 1) / 2) ≤ relDist (traceTrilinear φ) g := by
  rw [← sqrt_two_mul_zpow_div_two c]
  exact corollary_19 hc φ P hsro hcomp hsize

/-- **Corollary 19 (Asymptotic form)**: for any diverging sequence `c k → ∞` and any family of
strongly read-once linear branching programs `P k` on `3k` variables of size at most
`2^(k - 2 c(k) - 1)`, the relative distance from `traceTrilinear (φ k)` is eventually at least
`1/2 - 2^(-(c(k) + 1)/2)` and its truncation `min (relDist ...) (1/2)` converges to `1/2`. -/
theorem corollary_19_asymptotic
    {K : ℕ → Type*} [∀ k, Field (K k)] [∀ k, Finite (K k)] [∀ k, Algebra (ZMod 2) (K k)]
    (φ : ∀ k, (Fin k → ZMod 2) ≃ₗ[ZMod 2] K k)
    (c : ℕ → ℕ) (hc : Filter.Tendsto c Filter.atTop Filter.atTop)
    (g : ∀ k, (Fin (3 * k) → ZMod 2) → ZMod 2)
    (P : ∀ k, BoolLinearBP (3 * k))
    (hsro : ∀ k, (P k).IsStronglyReadOnce)
    (hcomp : ∀ k, (P k).Computes (g k))
    (hsize : ∀ᶠ k in Filter.atTop,
      ((P k).size : ℝ) ≤ (2 : ℝ) ^ ((k : ℤ) - 2 * (c k : ℤ) - 1)) :
    (∀ᶠ k in Filter.atTop,
      1 / 2 - (2 : ℝ) ^ (-((c k : ℝ) + 1) / 2) ≤ relDist (traceTrilinear (φ k)) (g k)) ∧
    Filter.Tendsto (fun k => min (relDist (traceTrilinear (φ k)) (g k)) (1 / 2))
      Filter.atTop (nhds (1 / 2)) := by
  have hev : ∀ᶠ k in Filter.atTop,
      1 / 2 - (2 : ℝ) ^ (-((c k : ℝ) + 1) / 2) ≤ relDist (traceTrilinear (φ k)) (g k) := by
    filter_upwards [Filter.tendsto_atTop.mp hc 2, hsize] with k hk2 hsz
    exact corollary_19_rpow hk2 (φ k) (P k) (hsro k) (hcomp k) hsz
  refine ⟨hev, ?_⟩
  have h_exp_top : Filter.Tendsto (fun k => ((c k : ℝ) + 1) / 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro B
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Filter.tendsto_atTop.mp hc (Nat.ceil (max 0 (2 * B))))
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
    have h1 : (Nat.ceil (max 0 (2 * B)) : ℝ) ≤ (c k : ℝ) := by exact_mod_cast hN k hk
    have h2 : 2 * B ≤ (Nat.ceil (max 0 (2 * B)) : ℝ) :=
      (le_max_right 0 (2 * B)).trans (Nat.le_ceil _)
    linarith
  have hinv_zero : Filter.Tendsto (fun k => (2 : ℝ) ^ (-((c k : ℝ) + 1) / 2))
      Filter.atTop (nhds 0) := by
    have hcongr : (fun k => (2 : ℝ) ^ (-((c k : ℝ) + 1) / 2)) =
        fun k => ((2 : ℝ) ^ (((c k : ℝ) + 1) / 2))⁻¹ := by
      ext k; rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    rw [hcongr]
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop_of_base_gt_one (2 : ℝ) (by norm_num)).comp h_exp_top)
  have hlow_tendsto : Filter.Tendsto (fun k => 1 / 2 - (2 : ℝ) ^ (-((c k : ℝ) + 1) / 2))
      Filter.atTop (nhds (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hinv_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [hev] with k hk
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-((c k : ℝ) + 1) / 2) := by positivity
    exact le_min hk (by linarith)
  · exact Filter.Eventually.of_forall fun k => min_le_right _ _

/-! ### Section 5: Concrete Non-Vacuity Witness -/

private def proj0BP (n : ℕ) (hn : 0 < n) : BoolLinearBP n where
  size := 3
  source := ⟨0, by decide⟩
  step := fun v =>
    match v.1 with
    | 0 => .query (LinearMap.proj ⟨0, hn⟩) ⟨1, by decide⟩ ⟨2, by decide⟩
    | 1 => .sink 0
    | _ => .sink 1
  rank := fun v => if v.1 = 0 then 1 else 0
  rank_lt_zero := fun v _ c0 _ h => by
    fin_cases v
    · simp only [BPStep.query.injEq] at h; obtain ⟨_, rfl, _⟩ := h; decide
    · cases h
    · cases h
  rank_lt_one := fun v _ _ c1 h => by
    fin_cases v
    · simp only [BPStep.query.injEq] at h; obtain ⟨_, _, rfl⟩ := h; decide
    · cases h
    · cases h

private theorem proj0BP_isStronglyReadOnce (n : ℕ) (hn : 0 < n) :
    (proj0BP n hn).IsStronglyReadOnce := by
  intro v
  fin_cases v
  · change (proj0BP n hn).Pre (proj0BP n hn).source ⊓ (proj0BP n hn).Post (proj0BP n hn).source = ⊥
    have hpre : (proj0BP n hn).Pre (proj0BP n hn).source = ⊥ := by
      rw [eq_bot_iff]; apply Submodule.span_le.mpr
      rintro q ⟨p, hp⟩
      cases p with
      | nil _ => rw [LinearBP.PathFrom.queries_nil] at hp; exact False.elim (List.not_mem_nil hp)
      | step _ _ _ _ hs hw rest =>
        have hlt := PathFrom.rank_lt_of_step hs hw rest
        change (if (0 : ℕ) = 0 then 1 else 0) < (if (0 : ℕ) = 0 then 1 else 0) at hlt
        omega
    rw [hpre, bot_inf_eq]
  · have hpost : (proj0BP n hn).Post ⟨1, show 1 < 3 from by decide⟩ = ⊥ := by
      rw [eq_bot_iff]; apply Submodule.span_le.mpr
      rintro q ⟨_, _, _, ⟨p⟩, hs⟩
      cases p with | nil _ => cases hs | step _ _ _ _ hs0 _ _ => cases hs0
    rw [hpost, inf_bot_eq]
  · have hpost : (proj0BP n hn).Post ⟨2, show 2 < 3 from by decide⟩ = ⊥ := by
      rw [eq_bot_iff]; apply Submodule.span_le.mpr
      rintro q ⟨_, _, _, ⟨p⟩, hs⟩
      cases p with | nil _ => cases hs | step _ _ _ _ hs0 _ _ => cases hs0
    rw [hpost, inf_bot_eq]

private theorem proj0BP_computes (n : ℕ) (hn : 0 < n) :
    (proj0BP n hn).Computes (fun x : Fin n → ZMod 2 => x ⟨0, hn⟩) := by
  intro x
  rw [LinearBP.eval_eq_evalAt]
  let v1 : Fin (proj0BP n hn).size := ⟨1, show 1 < 3 from by decide⟩
  let v2 : Fin (proj0BP n hn).size := ⟨2, show 2 < 3 from by decide⟩
  have hs0 : (proj0BP n hn).step (proj0BP n hn).source =
      .query (LinearMap.proj ⟨0, hn⟩) v1 v2 := rfl
  have hs1 : (proj0BP n hn).step v1 = .sink 0 := rfl
  have hs2 : (proj0BP n hn).step v2 = .sink 1 := rfl
  rcases zmod2_eq_zero_or_one (x ⟨0, hn⟩) with hx | hx
  · rw [LinearBP.evalAt_query_zero (proj0BP n hn) hs0 (by simpa using hx),
      LinearBP.evalAt_sink (proj0BP n hn) hs1]
    exact hx.symm
  · have hne : (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin n => ZMod 2) ⟨0, hn⟩) x ≠ 0 := by
      simp [hx]
    rw [LinearBP.evalAt_query_one (proj0BP n hn) hs0 hne,
      LinearBP.evalAt_sink (proj0BP n hn) hs2]
    exact hx.symm

/-- Concrete non-vacuity witness for `theorem_17` and `corollary_19`: on `n = 21` (`k = 7`, `c = 2`,
`d = 16`, `ε = 1/4 < 1/2`), `traceTrilinear φ` on `GaloisField 2 7` is a directional affine
extractor and the size-3 strongly read-once linear branching program computing `x ↦ x 0` satisfies
all hypotheses of Theorem 17 and Corollary 19. -/
theorem exists_theorem_17_nonvacuous :
    ∃ (φ : (Fin 7 → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 7) (P : BoolLinearBP (3 * 7)),
      IsDirectionalAffineExtractor (2 * 7 + 2) ((2 : ℝ) ^ (-(2 : ℤ))) (traceTrilinear φ) ∧
      ((2 : ℝ) ^ (-(2 : ℤ)) < 1 / 2) ∧
      P.IsStronglyReadOnce ∧
      P.Computes (fun x : Fin (3 * 7) → ZMod 2 => x ⟨0, by decide⟩) ∧
      (P.size : ℝ) ≤ (2 : ℝ) ^ ((7 : ℤ) - 2 * (2 : ℤ) - 1) ∧
      (1 - Real.sqrt (2 * (2 : ℝ) ^ (-(2 : ℤ)))) / 2 ≤
        relDist (traceTrilinear φ) (fun x : Fin (3 * 7) → ZMod 2 => x ⟨0, by decide⟩) := by
  obtain ⟨φ, hextr, _⟩ := exists_traceTrilinear_directionalAffineExtractor 7 2 (by decide)
  let P := proj0BP (3 * 7) (by decide)
  have hsro : P.IsStronglyReadOnce := proj0BP_isStronglyReadOnce (3 * 7) (by decide)
  have hcomp : P.Computes (fun x : Fin (3 * 7) → ZMod 2 => x ⟨0, by decide⟩) :=
    proj0BP_computes (3 * 7) (by decide)
  have hsize : (P.size : ℝ) ≤ (2 : ℝ) ^ ((7 : ℤ) - 2 * (2 : ℤ) - 1) := by
    change ((3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((7 : ℤ) - 2 * (2 : ℤ) - 1)
    norm_num
  refine ⟨φ, P, hextr, by norm_num, hsro, hcomp, hsize,
    corollary_19 (by decide : 2 ≤ 2) φ P hsro hcomp hsize⟩

end Papers.lipics_ccc_2022_4

end
