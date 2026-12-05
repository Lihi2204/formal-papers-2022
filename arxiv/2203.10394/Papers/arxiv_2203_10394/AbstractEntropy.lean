module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Achigar, "Abstract entropy and
   expansiveness", arXiv:2203.10394, https://arxiv.org/abs/2203.10394, DOI:
   https://doi.org/10.1016/j.bulsci.2026.103933. Original paper copyright (c) 2027 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10394.ExtRealArithmetic
public import Papers.arxiv_2203_10394.CoverSpaces

import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Abstract Entropy, Logarithmic Law, and Comparison of Entropies

Formalization of Mauricio Achigar's *Abstract entropy and expansiveness* (`arXiv:2203.10394`):
iterated one- and two-sided dynamical covers, abstract relative and total entropy, monotonicity,
cofinal limits, subadditivity and Fekete convergence for lower maps, the logarithmic law for
iterates and automorphisms, and entropy comparison via connections and conjugations.

## Main declarations

All declarations live in `namespace Papers.arxiv_2203_10394`:

- Dynamical covers: `dynCover`, `zDynCover`, and their shift, splitting, monotonicity,
  distributivity, iteration, symmetry, and connection APIs.
- Abstract entropy: `relEntropy`, `abstractEntropy`, `monotone_entropy_dynCover`,
  `relEntropy_eq_top_of_eq_top`, `abstractEntropy_eq_top_of_not_isFiniteEntropy`,
  `relEntropy_anti`, `IsCofinalSet.nonempty`, `IsCofinalSet.isDirected_ge`,
  `IsCofinalSet.atBot_neBot`, `abstractEntropy_eq_iSup_cofinal`, `tendsto_relEntropy_cofinal`,
  `entropy_dynCover_subadditive`, `tendsto_relEntropy_of_isLowerMap`,
  `relEntropy_eq_iInf_of_isLowerMap`, `relEntropy_le_entropy_of_isLowerMap`,
  `relEntropy_lt_top_of_isFiniteEntropy`, `relEntropy_meet_le`, `isEntropyFn_relEntropy`,
  `isLowerMap_relEntropy_of_isLowerConnection`.
- Logarithmic law: `relEntropy_iterate_le`, `mul_relEntropy_le_relEntropy_iterate`,
  `relEntropy_iterate_apply_le`, `abstractEntropy_iterate_le`, `abstractEntropy_iterate_of_pos`,
  `abstractEntropy_id_eq_zero_or_top`, `abstractEntropy_id_eq_zero_of_isMeet`,
  `abstractEntropy_iterate_zero_of_not_isFinite`,
  `abstractEntropy_iterate_of_isLowerMap_of_finite_entropy`,
  `abstractEntropy_iterate_of_isMeet_of_isFinite`,
  `exists_isMeetCoverSpace_isEntropyIso_zero_extMul_ne`,
  `exists_isCommCoverSpace_isLowerMorphism_id_top_entropy_zero`, `tendsto_relEntropy_zDynCover`,
  `relEntropy_symm_eq`, `abstractEntropy_symm_eq`, `abstractEntropy_zpow_of_ne_zero`,
  `abstractEntropy_zpow_of_isMeet_of_isFinite`, `abstractEntropy_zpow_eq_extMul_of_lt_top`.
- Comparison: `relEntropy_le_of_isUpperConnection`, `relEntropy_le_of_isLowerConnection`,
  `relEntropy_eq_of_isConnection`, `abstractEntropy_le_of_isUpperConnection`,
  `abstractEntropy_le_of_isLowerConnection`, `abstractEntropy_eq_of_isConnection`,
  `abstractEntropy_eq_of_areConjugate`.

## Source correspondence

Corresponds to `main.tex` (Sections 2.3–2.5):
, , ,
, , , ,
, , ,
, , ,
, .

## Formalization Notes

1.  and  at `m = 0`:
   - On a finite meet entropy space with an entropy isomorphism `e` satisfying `h(e) = ∞`, one has
     `h(id) = 0 ≠ ∞ = 0 · ∞` under the paper's `0 · ∞ = ∞` convention
     (`exists_isMeetCoverSpace_isEntropyIso_zero_extMul_ne`).
   - On a non-meet commutative finite entropy space, one can have `h(id) = ∞` while a lower
     morphism `λ` satisfies `h(λ) = 0`, violating `h(λ^0) = 0 · h(λ)` under both `0 · 0 = 0` and
     `extMul` (`exists_isCommCoverSpace_isLowerMorphism_id_top_entropy_zero`).
   Repaired statements hold for all `m ≥ 1`, for all `m` under `extMul` on meet cover spaces when
   `h(λ) < ∞`, and for all `m` under standard `0 * ∞ = 0` on finite meet entropy spaces.
-/

public section

open Filter Function
open scoped ENNReal Topology

namespace Papers.arxiv_2203_10394

/-! ### Iterated Dynamical Covers -/

section DynamicalCovers

variable {C : Type*} [CoverMeet C]

/-- One-sided iterated dynamical cover $\alpha_n^m[\lambda] = \bigwedge_{k=n}^m \lambda^k
\alpha$. -/
def dynCover (lam : C → C) (α : C) (n m : ℕ) : C := iterMeet (fun k ↦ lam^[k] α) n m

/-- Definitional unfolding of `dynCover`. -/
theorem dynCover_def (lam : C → C) (α : C) (n m : ℕ) :
    dynCover lam α n m = iterMeet (fun k ↦ lam^[k] α) n m := by rfl

/-- When `m ≤ n`, `dynCover lam α n m` collapses to `lam^[n] α`. -/
theorem dynCover_of_le (lam : C → C) (α : C) {n m : ℕ} (h : m ≤ n) :
    dynCover lam α n m = lam^[n] α := iterMeet_of_le (fun k ↦ lam^[k] α) h

/-- Diagonal dynamical cover `dynCover lam α n n = lam^[n] α`. -/
@[simp] theorem dynCover_self (lam : C → C) (α : C) (n : ℕ) :
    dynCover lam α n n = lam^[n] α := iterMeet_self (fun k ↦ lam^[k] α) n

/-- Base dynamical cover `dynCover lam α 0 0 = α`. -/
theorem dynCover_zero_zero (lam : C → C) (α : C) : dynCover lam α 0 0 = α := by simp

/-- Right-hand step identity for `dynCover`. -/
theorem dynCover_succ_right (lam : C → C) (α : C) {n m : ℕ} (h : n ≤ m) :
    dynCover lam α n (m + 1) = dynCover lam α n m ⊓ᶜ lam^[m + 1] α :=
  iterMeet_succ_right (fun k ↦ lam^[k] α) h

/-- Index shift identity for `dynCover`. -/
theorem dynCover_shift (lam : C → C) (α : C) (n m d : ℕ) :
    dynCover lam (lam^[d] α) n m = dynCover lam α (n + d) (m + d) := by
  rw [dynCover_def, dynCover_def, ← iterMeet_shift]
  congr 1; funext k; exact (Function.iterate_add_apply lam k d α).symm

/-- Dynamical cover of an iterate `lam^[m]` expressed as an iterated meet along multiples of `m`. -/
theorem dynCover_iter_eq (lam : C → C) (α : C) (m n k : ℕ) :
    dynCover (lam^[m]) α n k = iterMeet (fun j ↦ lam^[m * j] α) n k := by
  rw [dynCover_def]; congr 1; funext j; exact (congrFun (Function.iterate_mul lam m j) α).symm

/-- Two-sided dynamical cover $\alpha_n^m[e] = \bigwedge_{k=n}^m e^k \alpha$ for a permutation
`e : Equiv.Perm C` and `n, m : ℤ`. -/
def zDynCover (e : Equiv.Perm C) (α : C) (n m : ℤ) : C :=
  iterMeet (fun k : ℕ ↦ (e ^ (n + (k : ℤ))) α) 0 (m - n).toNat

/-- Definitional unfolding of `zDynCover`. -/
theorem zDynCover_def (e : Equiv.Perm C) (α : C) (n m : ℤ) :
    zDynCover e α n m = iterMeet (fun k : ℕ ↦ (e ^ (n + (k : ℤ))) α) 0 (m - n).toNat := by rfl

/-- When `m ≤ n`, `zDynCover e α n m` collapses to `(e ^ n) α`. -/
theorem zDynCover_of_le (e : Equiv.Perm C) (α : C) {n m : ℤ} (h : m ≤ n) :
    zDynCover e α n m = (e ^ n) α := by
  rw [zDynCover_def, show (m - n).toNat = 0 by omega, iterMeet_self, Nat.cast_zero, add_zero]

/-- Diagonal two-sided dynamical cover `zDynCover e α n n = (e ^ n) α`. -/
@[simp] theorem zDynCover_self (e : Equiv.Perm C) (α : C) (n : ℤ) :
    zDynCover e α n n = (e ^ n) α := zDynCover_of_le e α le_rfl

/-- On nonnegative indices `n ≤ m`, `zDynCover` coincides with `dynCover`. -/
theorem zDynCover_natCast (e : Equiv.Perm C) (α : C) {n m : ℕ} (hnm : n ≤ m) :
    zDynCover e α (n : ℤ) (m : ℤ) = dynCover e α n m := by
  rw [zDynCover_def, dynCover_def, show ((m : ℤ) - (n : ℤ)).toNat = m - n by omega]
  have hfun : (fun k : ℕ ↦ (e ^ ((n : ℤ) + (k : ℤ))) α) = fun k : ℕ ↦ (⇑e)^[k + n] α := by
    funext k
    rw [show (n : ℤ) + (k : ℤ) = ((k + n : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      Equiv.Perm.coe_pow]
  rw [hfun, iterMeet_shift (fun k ↦ (⇑e)^[k] α) 0 (m - n) n, zero_add, Nat.sub_add_cancel hnm]

private lemma iterMeet_congr {f g : ℕ → C} {n m : ℕ} (hnm : n ≤ m)
    (h : ∀ k, n ≤ k → k ≤ m → f k = g k) : iterMeet f n m = iterMeet g n m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simpa using h n le_rfl le_rfl
  | succ d ih =>
    rw [show n + (d + 1) = (n + d) + 1 by omega, iterMeet_succ_right f (by omega),
      iterMeet_succ_right g (by omega),
      ih (Nat.le_add_right n d) fun k hk1 hk2 ↦ h k hk1 (by omega),
      h (n + d + 1) (by omega) le_rfl]

variable [Preorder C]

/-- Left-hand step identity for `dynCover` in a cover space. -/
theorem dynCover_succ_left [IsCoverSpace C] (lam : C → C) (α : C) {n m : ℕ} (h : n ≤ m) :
    dynCover lam α n (m + 1) = lam^[n] α ⊓ᶜ dynCover lam α (n + 1) (m + 1) :=
  iterMeet_succ_left (fun k ↦ lam^[k] α) h

/-- Splitting `dynCover lam α n m` at an intermediate index `k`. -/
theorem dynCover_split [IsCoverSpace C] (lam : C → C) (α : C) {n k m : ℕ}
    (hnk : n ≤ k) (hkm : k < m) :
    dynCover lam α n m = dynCover lam α n k ⊓ᶜ dynCover lam α (k + 1) m :=
  iterMeet_split (fun j ↦ lam^[j] α) hnk hkm

/-- Every iterate `lam^[k] α` with `n ≤ k ≤ m` is refined by `dynCover lam α n m`. -/
theorem dynCover_le_of_mem [IsCoverSpace C] (lam : C → C) (α : C) {n k m : ℕ}
    (hnk : n ≤ k) (hkm : k ≤ m) : dynCover lam α n m ≤ lam^[k] α :=
  iterMeet_le_of_mem (fun j ↦ lam^[j] α) hnk hkm

/-- Subinterval monotonicity: widening `[n, m]` to `[n', m']` yields a finer dynamical cover. -/
theorem dynCover_le_dynCover [IsCoverSpace C] (lam : C → C) (α : C) {n' n m m' : ℕ}
    (hn : n' ≤ n) (hm : m ≤ m') (hnm : n ≤ m) :
    dynCover lam α n' m' ≤ dynCover lam α n m :=
  iterMeet_le_iterMeet (fun j ↦ lam^[j] α) hn hm hnm

/-- Monotonicity of `dynCover` in the cover argument when `lam` is monotone. -/
theorem dynCover_mono [IsCoverSpace C] {lam : C → C} (hlam : Monotone lam) {α β : C}
    (hab : α ≤ β) (n m : ℕ) : dynCover lam α n m ≤ dynCover lam β n m := by
  by_cases hnm : n ≤ m
  · exact iterMeet_mono hnm fun k _ _ ↦ hlam.iterate k hab
  · rw [dynCover_of_le _ _ (le_of_not_ge hnm), dynCover_of_le _ _ (le_of_not_ge hnm)]
    exact hlam.iterate n hab

/-- Cover-equivalence congruence of `dynCover` for monotone `lam`. -/
theorem dynCover_coverEquiv [IsCoverSpace C] {lam : C → C} (hlam : Monotone lam) {α β : C}
    (hab : α ≈ᶜ β) (n m : ℕ) : dynCover lam α n m ≈ᶜ dynCover lam β n m :=
  ⟨dynCover_mono hlam hab.1 n m, dynCover_mono hlam hab.2 n m⟩

/-- On a commutative cover space, `dynCover` of a cover morphism distributes over `⊓ᶜ` up to
`≈ᶜ`. -/
theorem dynCover_meet_equiv [IsCoverSpace C] [IsCommCoverSpace C] {lam : C → C}
    (hlam : IsCoverMorphism lam) (α β : C) (n m : ℕ) :
    dynCover lam (α ⊓ᶜ β) n m ≈ᶜ dynCover lam α n m ⊓ᶜ dynCover lam β n m := by
  by_cases hnm : n ≤ m
  · have h1 : dynCover lam (α ⊓ᶜ β) n m ≈ᶜ iterMeet (fun k ↦ lam^[k] α ⊓ᶜ lam^[k] β) n m :=
      ⟨iterMeet_mono hnm fun k _ _ ↦ ((hlam.iterate k).2 α β).1,
       iterMeet_mono hnm fun k _ _ ↦ ((hlam.iterate k).2 α β).2⟩
    exact h1.trans (IsCommCoverSpace.iterMeet_meet (fun k ↦ lam^[k] α) (fun k ↦ lam^[k] β) hnm).symm
  · rw [dynCover_of_le _ _ (le_of_not_ge hnm), dynCover_of_le _ _ (le_of_not_ge hnm),
      dynCover_of_le _ _ (le_of_not_ge hnm)]
    exact (hlam.iterate n).2 α β

/-- On a meet cover space, dynamical covers of `id` are equivalent to the original cover. -/
theorem dynCover_id_equiv [IsCoverSpace C] [IsMeetCoverSpace C] (α : C) (n m : ℕ) :
    dynCover id α n m ≈ᶜ α := by
  by_cases hnm : n ≤ m
  · exact ⟨(dynCover_le_of_mem id α le_rfl hnm).trans_eq (by simp),
      (IsMeetCoverSpace.le_iterMeet_iff hnm).mpr fun _ _ _ ↦ by simp⟩
  · rw [dynCover_of_le id α (le_of_not_ge hnm)]; simp

/-- For a lower map `lam`, `lam^[m]` refines the shifted dynamical cover. -/
theorem IsLowerMap.iterate_dynCover_le [IsCoverSpace C] {h : C → ℝ≥0∞} {lam : C → C}
    (hlam : IsLowerMap h h lam) (α : C) (m : ℕ) {n k : ℕ} (hnk : n ≤ k) :
    lam^[m] (dynCover lam α n k) ≤ dynCover lam (lam^[m] α) n k := by
  rw [dynCover_def, dynCover_def]
  refine ((hlam.iterate m).map_iterMeet_le (fun j ↦ lam^[j] α) hnk).trans_eq ?_
  congr 1; funext j; simp only [Function.comp_apply, ← Function.iterate_add_apply, add_comm m j]

private lemma iterMeet_dynCover_blocks [IsCoverSpace C] (lam : C → C) (α : C) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    iterMeet (fun k ↦ dynCover lam α (m * k) (m * k + m - 1)) 0 (n - 1) =
      dynCover lam α 0 (m * n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hsub, iterMeet_succ_right _ (Nat.zero_le _), ih]
    have h1 : (k - 1) + 1 = k := by omega
    have hmk : 1 ≤ m * k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hmul : m * (k + 1) = m * k + m := by ring
    have hsplit := dynCover_split lam α (n := 0) (k := m * k - 1) (m := m * (k + 1) - 1)
      (Nat.zero_le _) (by omega)
    rw [show (m * k - 1) + 1 = m * k by omega, hmul] at hsplit
    rw [h1, hmul]; exact hsplit.symm

private lemma iterMeet_reverse [IsCoverSpace C] [IsCommCoverSpace C] (f : ℕ → C) (N : ℕ) :
    iterMeet f 0 N ≈ᶜ iterMeet (fun k ↦ f (N - k)) 0 N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [iterMeet_succ_right f (Nat.zero_le N), iterMeet_succ_left _ (Nat.zero_le N)]
    have hshift : iterMeet (fun k ↦ f (N + 1 - k)) 1 (N + 1) =
        iterMeet (fun k ↦ f (N - k)) 0 N := by
      simpa only [zero_add, Nat.succ_sub_succ_eq_sub] using
        (iterMeet_shift (fun k ↦ f (N + 1 - k)) 0 N 1).symm
    rw [Nat.sub_zero, hshift]
    exact (IsCoverSpace.coverEquiv_meet ih coverEquiv_rfl).trans (IsCommCoverSpace.meet_comm _ _)

/-- Shifting a symmetric bilateral dynamical cover to `[0, 2n]` via `e ^ (-n)` when `e.symm` is a
cover morphism. -/
theorem zDynCover_symm_shift [IsCoverSpace C] {e : Equiv.Perm C}
    (he : IsCoverMorphism (e.symm : C → C)) (α : C) (n : ℕ) :
    zDynCover e α (-(n : ℤ)) (n : ℤ) ≈ᶜ (e ^ (-(n : ℤ))) (dynCover e α 0 (2 * n)) := by
  have hcoe : (⇑(e ^ (-(n : ℤ))) : C → C) = (⇑e.symm)^[n] := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow]; rfl
  have hmap := (hcoe ▸ he.iterate n : IsCoverMorphism ⇑(e ^ (-(n : ℤ)))).map_iterMeet
    (fun k ↦ (⇑e)^[k] α) (Nat.zero_le (2 * n))
  have hfun : (⇑(e ^ (-(n : ℤ))) ∘ fun k : ℕ ↦ (⇑e)^[k] α) =
      fun k : ℕ ↦ (e ^ (-(n : ℤ) + (k : ℤ))) α := by
    funext k
    simp only [Function.comp_apply, ← Equiv.Perm.coe_pow, ← zpow_natCast, ← Equiv.Perm.mul_apply,
      ← zpow_add]
  rw [zDynCover_def, show ((n : ℤ) - -(n : ℤ)).toNat = 2 * n by omega, ← hfun]
  exact hmap.symm

/-- On a commutative cover space, symmetric bilateral covers of `e` and `e⁻¹` are
cover-equivalent. -/
theorem zDynCover_inv_equiv [IsCoverSpace C] [IsCommCoverSpace C]
    (e : Equiv.Perm C) (α : C) (n : ℕ) :
    zDynCover e α (-(n : ℤ)) (n : ℤ) ≈ᶜ zDynCover e⁻¹ α (-(n : ℤ)) (n : ℤ) := by
  rw [zDynCover_def, zDynCover_def, show ((n : ℤ) - -(n : ℤ)).toNat = 2 * n by omega]
  refine (iterMeet_reverse (fun k : ℕ ↦ (e ^ (-(n : ℤ) + (k : ℤ))) α) (2 * n)).trans ?_
  have heq : iterMeet (fun k : ℕ ↦ (e ^ (-(n : ℤ) + ((2 * n - k : ℕ) : ℤ))) α) 0 (2 * n) =
      iterMeet (fun k : ℕ ↦ (e⁻¹ ^ (-(n : ℤ) + (k : ℤ))) α) 0 (2 * n) := by
    refine iterMeet_congr (Nat.zero_le _) fun k _ hk ↦ ?_
    rw [show -(n : ℤ) + ((2 * n - k : ℕ) : ℤ) = -(-(n : ℤ) + (k : ℤ)) by
      rw [Nat.cast_sub hk]; push_cast; ring, zpow_neg, ← inv_zpow]
  rw [heq]

/-- Every factor `(e ^ k) α` with `n ≤ k ≤ m` is refined by `zDynCover e α n m`. -/
theorem zDynCover_le_of_mem [IsCoverSpace C] (e : Equiv.Perm C) (α : C) {n k m : ℤ}
    (hnk : n ≤ k) (hkm : k ≤ m) : zDynCover e α n m ≤ (e ^ k) α := by
  rw [zDynCover_def]
  have hj := iterMeet_le_of_mem (fun j : ℕ ↦ (e ^ (n + (j : ℤ))) α) (n := 0) (k := (k - n).toNat)
    (m := (m - n).toNat) (Nat.zero_le _) (by omega)
  rwa [show n + ((k - n).toNat : ℤ) = k by omega] at hj

/-- Subinterval monotonicity for two-sided dynamical covers. -/
theorem zDynCover_le_zDynCover [IsCoverSpace C] (e : Equiv.Perm C) (α : C) {n' n m m' : ℤ}
    (hn : n' ≤ n) (hm : m ≤ m') (hnm : n ≤ m) : zDynCover e α n' m' ≤ zDynCover e α n m := by
  rw [zDynCover_def, zDynCover_def]
  let d : ℕ := (n - n').toNat
  have hfun : (fun k : ℕ ↦ (e ^ (n + (k : ℤ))) α) =
      fun k : ℕ ↦ (e ^ (n' + ((k + d : ℕ) : ℤ))) α := by funext k; congr 2; omega
  rw [hfun, iterMeet_shift (fun k : ℕ ↦ (e ^ (n' + (k : ℤ))) α) 0 (m - n).toNat d, zero_add]
  exact iterMeet_le_iterMeet _ (Nat.zero_le d) (by omega) (by omega)

end DynamicalCovers

section ConnectionDynCover

variable {C₁ C₂ : Type*} [Preorder C₁] [CoverMeet C₁] [Preorder C₂] [CoverMeet C₂]

/-- Lower connections map dynamical covers to refinements of target dynamical covers. -/
theorem IsLowerConnection.map_dynCover_le [IsCoverSpace C₂]
    {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {μ : C₁ → C₂}
    (hμ : IsLowerConnection h₁ h₂ lam₁ lam₂ μ) (hlam₂ : Monotone lam₂)
    (α : C₁) {n m : ℕ} (hnm : n ≤ m) :
    μ (dynCover lam₁ α n m) ≤ dynCover lam₂ (μ α) n m := by
  rw [dynCover_def, dynCover_def]
  exact (hμ.1.map_iterMeet_le (fun k ↦ lam₁^[k] α) hnm).trans
    (iterMeet_mono hnm fun k _ _ ↦ (hμ.iterate hlam₂ k).2 α)

/-- Upper connections satisfy the reverse refinement on dynamical covers. -/
theorem IsUpperConnection.dynCover_le_map [IsCoverSpace C₂]
    {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {μ : C₁ → C₂}
    (hμ : IsUpperConnection h₁ h₂ lam₁ lam₂ μ) (hlam₂ : Monotone lam₂)
    (α : C₁) {n m : ℕ} (hnm : n ≤ m) :
    dynCover lam₂ (μ α) n m ≤ μ (dynCover lam₁ α n m) := by
  rw [dynCover_def, dynCover_def]
  exact (iterMeet_mono hnm fun k _ _ ↦ (hμ.iterate hlam₂ k).2 α).trans
    (hμ.1.le_map_iterMeet (fun k ↦ lam₁^[k] α) hnm)

end ConnectionDynCover

/-! ### Abstract Entropy and Basic Properties -/

section AbstractEntropyDefs

variable {C : Type*} [CoverMeet C]

/-- Entropy of `lam` relative to a cover `α`. -/
noncomputable def relEntropy (h : C → ℝ≥0∞) (lam : C → C) (α : C) : ℝ≥0∞ :=
  Filter.limsup (fun n : ℕ ↦ h (dynCover lam α 0 (n - 1)) / (n : ℝ≥0∞)) Filter.atTop

/-- Abstract entropy of a map `lam`. -/
noncomputable def abstractEntropy (h : C → ℝ≥0∞) (lam : C → C) : ℝ≥0∞ :=
  ⨆ α : C, relEntropy h lam α

/-- Definitional unfolding of `relEntropy`. -/
theorem relEntropy_def (h : C → ℝ≥0∞) (lam : C → C) (α : C) :
    relEntropy h lam α =
      Filter.limsup (fun n : ℕ ↦ h (dynCover lam α 0 (n - 1)) / (n : ℝ≥0∞)) Filter.atTop := by rfl

/-- Definitional unfolding of `abstractEntropy`. -/
theorem abstractEntropy_def (h : C → ℝ≥0∞) (lam : C → C) :
    abstractEntropy h lam = ⨆ α : C, relEntropy h lam α := by rfl

/-- Relative entropy is bounded above by abstract entropy. -/
theorem relEntropy_le_abstractEntropy (h : C → ℝ≥0∞) (lam : C → C) (α : C) :
    relEntropy h lam α ≤ abstractEntropy h lam := le_iSup (relEntropy h lam) α

/-- Equivalent shifted `limsup` formula for `relEntropy`. -/
theorem relEntropy_eq_limsup_succ (h : C → ℝ≥0∞) (lam : C → C) (α : C) :
    relEntropy h lam α =
      Filter.limsup (fun n : ℕ ↦ h (dynCover lam α 0 n) / ((n + 1 : ℕ) : ℝ≥0∞)) Filter.atTop := by
  rw [relEntropy_def]
  simpa only [Nat.add_sub_cancel] using
    (Filter.limsup_nat_add (fun n : ℕ ↦ h (dynCover lam α 0 (n - 1)) / (n : ℝ≥0∞)) 1).symm

end AbstractEntropyDefs

private lemma eq_top_of_forall_natCast_le {x : ℝ≥0∞} (hx : ∀ K : ℕ, (K : ℝ≥0∞) ≤ x) : x = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_)
  obtain ⟨K, hK⟩ := exists_nat_gt c.toReal
  exact ((ENNReal.ofReal_toReal hc.ne).symm.trans_le
    ((ENNReal.ofReal_le_ofReal hK.le).trans_eq (ENNReal.ofReal_natCast K))).trans (hx K)

private lemma tendsto_const_div_nat_zero {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    Filter.Tendsto (fun n : ℕ ↦ a / (n : ℝ≥0∞)) Filter.atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr ha)

section BasicEntropyProps

variable {C : Type*} [Preorder C] [CoverMeet C]

/-- Monotonicity of `n ↦ h (dynCover lam α 0 (n - 1))` on `n ≥ 1`. -/
theorem monotone_entropy_dynCover [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h]
    (lam : C → C) (α : C) {n : ℕ} (hn : 1 ≤ n) :
    h (dynCover lam α 0 (n - 1)) ≤ h (dynCover lam α 0 n) :=
  IsEntropyFn.anti (dynCover_le_dynCover lam α le_rfl (by omega) (Nat.zero_le _))

/-- If `h α = ⊤`, then `relEntropy h lam α = ⊤`. -/
theorem relEntropy_eq_top_of_eq_top [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h]
    (lam : C → C) {α : C} (hα : h α = ⊤) : relEntropy h lam α = ⊤ := by
  rw [relEntropy_def]
  have hconst : (fun n : ℕ ↦ h (dynCover lam α 0 (n - 1)) / (n : ℝ≥0∞)) = fun _ ↦ ⊤ := by
    funext n
    have htop : h (dynCover lam α 0 (n - 1)) = ⊤ := top_unique <| by
      rw [← hα]
      exact IsEntropyFn.anti ((dynCover_le_of_mem lam α le_rfl (Nat.zero_le _)).trans_eq (by simp))
    rw [htop, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)]
  rw [hconst, Filter.limsup_const]

/-- On a non-finite entropy space, every map has infinite abstract entropy. -/
theorem abstractEntropy_eq_top_of_not_isFiniteEntropy [IsCoverSpace C] {h : C → ℝ≥0∞}
    [IsEntropyFn h] (lam : C → C) (hinf : ¬ IsFiniteEntropy h) : abstractEntropy h lam = ⊤ := by
  obtain ⟨α, hα⟩ := not_forall.mp hinf
  exact top_unique ((relEntropy_eq_top_of_eq_top lam (top_unique (le_of_not_gt hα))).ge.trans
    (relEntropy_le_abstractEntropy h lam α))

/-- Antitonicity of relative entropy for monotone maps. -/
theorem relEntropy_anti [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h] {lam : C → C}
    (hlam : Monotone lam) {α β : C} (hab : α ≤ β) : relEntropy h lam β ≤ relEntropy h lam α := by
  rw [relEntropy_def, relEntropy_def]
  exact Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦
    ENNReal.div_le_div_right (IsEntropyFn.anti (dynCover_mono hlam hab 0 (n - 1))) _)

/-- Cover-equivalent covers have equal relative entropy for monotone `lam`. -/
theorem relEntropy_eq_of_coverEquiv [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h] {lam : C → C}
    (hlam : Monotone lam) {α β : C} (hab : α ≈ᶜ β) : relEntropy h lam α = relEntropy h lam β :=
  le_antisymm (relEntropy_anti hlam hab.2) (relEntropy_anti hlam hab.1)

/-- Every cofinal subset of a cover space is nonempty. -/
theorem IsCofinalSet.nonempty [IsCoverSpace C] {S : Set C} (hS : IsCofinalSet S) : Nonempty S :=
  let ⟨α⟩ := IsCoverSpace.nonempty (C := C); let ⟨β, hβS, _⟩ := hS α; ⟨⟨β, hβS⟩⟩

/-- Every cofinal subset of a cover space is downward directed. -/
theorem IsCofinalSet.isDirected_ge [IsCoverSpace C] {S : Set C} (hS : IsCofinalSet S) :
    IsDirected S (· ≥ ·) :=
  ⟨fun a b ↦ let ⟨γ, hγS, hγle⟩ := hS (a.1 ⊓ᶜ b.1)
    ⟨⟨γ, hγS⟩, hγle.trans (IsCoverSpace.meet_le_left _ _),
      hγle.trans (IsCoverSpace.meet_le_right _ _)⟩⟩

/-- The downward filter `Filter.atBot` on a cofinal subset of a cover space is nontrivial. -/
theorem IsCofinalSet.atBot_neBot [IsCoverSpace C] {S : Set C} (hS : IsCofinalSet S) :
    (Filter.atBot : Filter S).NeBot := by
  let _instN : Nonempty S := hS.nonempty
  let _instC : IsCodirectedOrder S := ⟨fun a b ↦
    let ⟨c, hca, hcb⟩ := hS.isDirected_ge.directed a b; ⟨c, hca, hcb⟩⟩
  exact Filter.atBot_neBot

/-- Supremum characterization of abstract entropy along a cofinal subset. -/
theorem abstractEntropy_eq_iSup_cofinal [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h]
    {lam : C → C} (hlam : Monotone lam) {S : Set C} (hS : IsCofinalSet S) :
    abstractEntropy h lam = ⨆ α ∈ S, relEntropy h lam α := by
  refine le_antisymm (iSup_le fun α ↦ ?_) (iSup₂_le fun α _ ↦ relEntropy_le_abstractEntropy h lam α)
  obtain ⟨β, hβS, hβα⟩ := hS α
  exact (relEntropy_anti hlam hβα).trans (le_biSup (relEntropy h lam) hβS)

/-- Directed-limit characterization of abstract entropy along a cofinal subset. -/
theorem tendsto_relEntropy_cofinal [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h]
    {lam : C → C} (hlam : Monotone lam) {S : Set C} (hS : IsCofinalSet S) :
    Filter.Tendsto (fun α : S ↦ relEntropy h lam α.1) Filter.atBot (𝓝 (abstractEntropy h lam)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ Filter.Eventually.of_forall fun α ↦
    (relEntropy_le_abstractEntropy h lam α.1).trans_lt hb⟩
  rw [abstractEntropy_eq_iSup_cofinal hlam hS, lt_iSup_iff] at ha
  obtain ⟨α₀, hα₀⟩ := ha; rw [lt_iSup_iff] at hα₀; obtain ⟨hα₀S, ha_lt⟩ := hα₀
  filter_upwards [Filter.eventually_le_atBot (⟨α₀, hα₀S⟩ : S)] with α hα
  exact ha_lt.trans_le (relEntropy_anti hlam hα)

/-- Subadditivity of `n ↦ h (dynCover lam α 0 (n - 1))` for a lower map. -/
theorem entropy_dynCover_subadditive [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h]
    {lam : C → C} (hlam : IsLowerMap h h lam) (α : C) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    h (dynCover lam α 0 (m + n - 1)) ≤
      h (dynCover lam α 0 (m - 1)) + h (dynCover lam α 0 (n - 1)) := by
  have hsplit : dynCover lam α 0 (m + n - 1) =
      dynCover lam α 0 (m - 1) ⊓ᶜ dynCover lam α m (m + n - 1) := by
    have hs := dynCover_split lam α (n := 0) (k := m - 1) (m := m + n - 1) (Nat.zero_le _)
      (by omega)
    rwa [show m - 1 + 1 = m by omega] at hs
  have hle : lam^[m] (dynCover lam α 0 (n - 1)) ≤ dynCover lam α m (m + n - 1) := by
    rw [show dynCover lam α m (m + n - 1) = dynCover lam (lam^[m] α) 0 (n - 1) by
      rw [dynCover_shift, zero_add, show n - 1 + m = m + n - 1 by omega]]
    exact hlam.iterate_dynCover_le α m (Nat.zero_le _)
  calc h (dynCover lam α 0 (m + n - 1))
      = h (dynCover lam α 0 (m - 1) ⊓ᶜ dynCover lam α m (m + n - 1)) := by rw [hsplit]
    _ ≤ h (dynCover lam α 0 (m - 1)) + h (dynCover lam α m (m + n - 1)) :=
        IsEntropyFn.meet_add_le _ _
    _ ≤ h (dynCover lam α 0 (m - 1)) + h (lam^[m] (dynCover lam α 0 (n - 1))) :=
        add_le_add_right (IsEntropyFn.anti hle) _
    _ ≤ h (dynCover lam α 0 (m - 1)) + h (dynCover lam α 0 (n - 1)) :=
        add_le_add_right ((hlam.iterate m).2.2 _) _

/-- Fekete convergence of relative entropy for a lower map. -/
theorem tendsto_relEntropy_of_isLowerMap [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h]
    {lam : C → C} (hlam : IsLowerMap h h lam) (α : C) :
    Filter.Tendsto (fun n : ℕ ↦ h (dynCover lam α 0 (n - 1)) / (n : ℝ≥0∞)) Filter.atTop
      (𝓝 (relEntropy h lam α)) :=
  tendsto_div_eq_limsup_of_subadditive_of_monotone
    (fun _ _ hm hn ↦ entropy_dynCover_subadditive hlam α hm hn)
    (fun _ hn ↦ monotone_entropy_dynCover lam α hn)

/-- Infimum formula for relative entropy of a lower map. -/
theorem relEntropy_eq_iInf_of_isLowerMap [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h]
    {lam : C → C} (hlam : IsLowerMap h h lam) (α : C) :
    relEntropy h lam α =
      ⨅ n : {n : ℕ // 1 ≤ n}, h (dynCover lam α 0 (n.1 - 1)) / (n.1 : ℝ≥0∞) :=
  limsup_div_nat_eq_iInf_of_subadditive_of_monotone
    (fun _ _ hm hn ↦ entropy_dynCover_subadditive hlam α hm hn)
    (fun _ hn ↦ monotone_entropy_dynCover lam α hn)

/-- Relative entropy of a lower map at `α` is at most `h α`. -/
theorem relEntropy_le_entropy_of_isLowerMap [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h]
    {lam : C → C} (hlam : IsLowerMap h h lam) (α : C) : relEntropy h lam α ≤ h α := by
  rw [relEntropy_eq_iInf_of_isLowerMap hlam α]
  simpa using iInf_le (fun n : {n : ℕ // 1 ≤ n} ↦ h (dynCover lam α 0 (n.1 - 1)) / (n.1 : ℝ≥0∞))
    ⟨1, le_rfl⟩

/-- Relative entropy of a lower map is finite on a finite entropy space. -/
theorem relEntropy_lt_top_of_isFiniteEntropy [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h]
    {lam : C → C} (hlam : IsLowerMap h h lam) (hfin : IsFiniteEntropy h) (α : C) :
    relEntropy h lam α < ⊤ := (relEntropy_le_entropy_of_isLowerMap hlam α).trans_lt (hfin α)

/-- Subadditivity of relative entropy for a cover morphism on a commutative entropy space. -/
theorem relEntropy_meet_le [IsCoverSpace C] [IsCommCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h]
    {lam : C → C} (hlam : IsCoverMorphism lam) (α β : C) :
    relEntropy h lam (α ⊓ᶜ β) ≤ relEntropy h lam α + relEntropy h lam β := by
  rw [relEntropy_def, relEntropy_def, relEntropy_def]
  refine (Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ ?_)).trans
    (limsup_add_le Filter.atTop _ _)
  rw [← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  rw [IsEntropyFn.eq_of_coverEquiv (h := h) (dynCover_meet_equiv hlam α β 0 (n - 1))]
  exact IsEntropyFn.meet_add_le _ _

/-- Relative entropy defines a new entropy function when `C` is commutative and `lam` is a
morphism. -/
theorem isEntropyFn_relEntropy [IsCoverSpace C] [IsCommCoverSpace C] {h : C → ℝ≥0∞}
    [IsEntropyFn h] {lam : C → C} (hlam : IsCoverMorphism lam) :
    IsEntropyFn (relEntropy h lam) :=
  ⟨fun hab ↦ relEntropy_anti hlam.1 hab, fun α β ↦ relEntropy_meet_le hlam α β⟩

/-- A self-lower-connection `μ` for `(lam, h)` is also a lower map for `relEntropy h lam`. -/
theorem isLowerMap_relEntropy_of_isLowerConnection [IsCoverSpace C] {h : C → ℝ≥0∞}
    [IsEntropyFn h] {lam μ : C → C} (hlam : Monotone lam)
    (hμ : IsLowerConnection h h lam lam μ) :
    IsLowerMap (relEntropy h lam) (relEntropy h lam) μ := by
  refine ⟨hμ.1.1, hμ.1.2.1, fun α ↦ ?_⟩
  rw [relEntropy_def, relEntropy_def]
  exact Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ ENNReal.div_le_div_right
    ((IsEntropyFn.anti (hμ.map_dynCover_le hlam α (Nat.zero_le _))).trans (hμ.1.2.2 _)) _)

end BasicEntropyProps

/-! ### The Logarithmic Law -/

section LogarithmicLaw

variable {C : Type*} [Preorder C] [CoverMeet C]

/-- Power upper bound for relative entropy (`(1)`). -/
theorem relEntropy_iterate_le [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h]
    (lam : C → C) (α : C) {m : ℕ} (hm : 1 ≤ m) :
    relEntropy h (lam^[m]) α ≤ (m : ℝ≥0∞) * relEntropy h lam α := by
  rw [relEntropy_def, relEntropy_def]
  have hle : Filter.limsup (fun n : ℕ ↦ h (dynCover (lam^[m]) α 0 (n - 1)) / (n : ℝ≥0∞))
      Filter.atTop ≤
      Filter.limsup (fun n : ℕ ↦ h (dynCover lam α 0 (m * n - 1)) / (n : ℝ≥0∞)) Filter.atTop := by
    refine Filter.limsup_le_limsup (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    refine ENNReal.div_le_div_right (IsEntropyFn.anti ?_) _
    rw [dynCover_def, dynCover_iter_eq]
    have hstrict : StrictMono (fun j : ℕ ↦ m * j) := fun a b hab ↦ by nlinarith
    have hmul : m * (n - 1) + m = m * n := by rw [← mul_add_one, Nat.sub_add_cancel hn]
    exact iterMeet_comp_le_of_strictMono (fun k ↦ lam^[k] α) hstrict (Nat.zero_le _)
      (by simp) (by omega)
  exact hle.trans (limsup_div_nat_mul_le (fun k ↦ h (dynCover lam α 0 (k - 1))) hm)

/-- Extended-multiplication form of `relEntropy_iterate_le` (`(1)`). -/
theorem relEntropy_iterate_le_extMul [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h]
    (lam : C → C) (α : C) {m : ℕ} (hm : 1 ≤ m) :
    relEntropy h (lam^[m]) α ≤ extMul (m : ℝ≥0∞) (relEntropy h lam α) := by
  rw [natCast_extMul (by omega)]; exact relEntropy_iterate_le lam α hm

/-- Power lower bound on the `m`-block dynamical cover for lower maps
(`(2)`). -/
theorem mul_relEntropy_le_relEntropy_iterate [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h]
    {lam : C → C} (hlam : IsLowerMap h h lam) (α : C) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ≥0∞) * relEntropy h lam α ≤ relEntropy h (lam^[m]) (dynCover lam α 0 (m - 1)) := by
  refine le_of_tendsto_of_tendsto (tendsto_div_nat_mul (tendsto_relEntropy_of_isLowerMap hlam α) hm)
    (tendsto_relEntropy_of_isLowerMap (hlam.iterate m) (dynCover lam α 0 (m - 1)))
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ENNReal.div_le_div_right (IsEntropyFn.anti ?_) _⟩)
  rw [dynCover_iter_eq, ← iterMeet_dynCover_blocks lam α hm hn]
  refine iterMeet_mono (Nat.zero_le _) fun k _ _ ↦ ?_
  rw [show dynCover lam α (m * k) (m * k + m - 1) = dynCover lam (lam^[m * k] α) 0 (m - 1) by
    rw [dynCover_shift, zero_add, show m - 1 + m * k = m * k + m - 1 by omega]]
  exact hlam.iterate_dynCover_le α (m * k) (Nat.zero_le _)

/-- Pushing a cover forward along iterates of a lower map cannot increase relative entropy
(`(3)`). -/
theorem relEntropy_iterate_apply_le [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h]
    {lam : C → C} (hlam : IsLowerMap h h lam) (α : C) (m : ℕ) :
    relEntropy h lam (lam^[m] α) ≤ relEntropy h lam α := by
  rw [relEntropy_def, relEntropy_def]
  exact Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ ENNReal.div_le_div_right
    ((IsEntropyFn.anti (hlam.iterate_dynCover_le α m (Nat.zero_le _))).trans
      ((hlam.iterate m).2.2 _)) _)

/-- Power upper bound for abstract entropy. -/
theorem abstractEntropy_iterate_le [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h]
    (lam : C → C) {m : ℕ} (hm : 1 ≤ m) :
    abstractEntropy h (lam^[m]) ≤ (m : ℝ≥0∞) * abstractEntropy h lam :=
  iSup_le fun α ↦ (relEntropy_iterate_le lam α hm).trans
    (mul_le_mul_right (relEntropy_le_abstractEntropy h lam α) _)

/-- Logarithmic law for positive powers of a lower map. -/
theorem abstractEntropy_iterate_of_pos [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h]
    {lam : C → C} (hlam : IsLowerMap h h lam) {m : ℕ} (hm : 1 ≤ m) :
    abstractEntropy h (lam^[m]) = (m : ℝ≥0∞) * abstractEntropy h lam := by
  refine le_antisymm (abstractEntropy_iterate_le lam hm) ?_
  rw [abstractEntropy_def, ENNReal.mul_iSup]
  exact iSup_le fun α ↦ (mul_relEntropy_le_relEntropy_iterate hlam α hm).trans
    (relEntropy_le_abstractEntropy h (lam^[m]) _)

/-- Extended-multiplication form of `abstractEntropy_iterate_of_pos`. -/
theorem abstractEntropy_iterate_eq_extMul_of_pos [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h]
    {lam : C → C} (hlam : IsLowerMap h h lam) {m : ℕ} (hm : 1 ≤ m) :
    abstractEntropy h (lam^[m]) = extMul (m : ℝ≥0∞) (abstractEntropy h lam) := by
  rw [natCast_extMul (by omega)]; exact abstractEntropy_iterate_of_pos hlam hm

/-- The abstract entropy of `id` on any entropy space is either `0` or `⊤`. -/
theorem abstractEntropy_id_eq_zero_or_top [IsCoverSpace C] (h : C → ℝ≥0∞) [IsEntropyFn h] :
    abstractEntropy h id = 0 ∨ abstractEntropy h id = ⊤ := by
  have h2 : abstractEntropy h id = (2 : ℝ≥0∞) * abstractEntropy h id := by
    simpa [Function.iterate_id] using
      abstractEntropy_iterate_of_pos (isLowerMap_id h) (m := 2) (by omega)
  rcases eq_or_ne (abstractEntropy h id) ⊤ with htop | hne
  · exact Or.inr htop
  · exact Or.inl ((ENNReal.add_left_inj hne).mp (by simpa [two_mul] using h2.symm))

/-- On a finite meet entropy space, the identity map has zero abstract entropy. -/
theorem abstractEntropy_id_eq_zero_of_isMeet [IsCoverSpace C] [IsMeetCoverSpace C]
    {h : C → ℝ≥0∞} [IsEntropyFn h] (hfin : IsFiniteEntropy h) : abstractEntropy h id = 0 := by
  rw [abstractEntropy_def]
  refine le_antisymm (iSup_le fun α ↦ ?_) bot_le
  exact ((tendsto_const_div_nat_zero (hfin α).ne).congr fun n ↦ by
    rw [IsEntropyFn.eq_of_coverEquiv (h := h) (dynCover_id_equiv α 0 (n - 1))]).limsup_eq.le

/-- On a non-finite entropy space, `m = 0` holds under `extMul` (`0 · ⊤ = ⊤`). -/
theorem abstractEntropy_iterate_zero_of_not_isFinite [IsCoverSpace C] {h : C → ℝ≥0∞}
    [IsEntropyFn h] (lam : C → C) (hinf : ¬ IsFiniteEntropy h) :
    abstractEntropy h (lam^[0]) = extMul 0 (abstractEntropy h lam) := by
  rw [Function.iterate_zero, abstractEntropy_eq_top_of_not_isFiniteEntropy id hinf,
    abstractEntropy_eq_top_of_not_isFiniteEntropy lam hinf, zero_extMul_top]

/-- Repaired logarithmic law for all `m : ℕ` under `extMul` on a meet cover space when
`abstractEntropy h lam < ⊤`. -/
theorem abstractEntropy_iterate_of_isLowerMap_of_finite_entropy [IsCoverSpace C]
    [IsMeetCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h] {lam : C → C}
    (hlam : IsLowerMap h h lam) (hlt : abstractEntropy h lam < ⊤) (m : ℕ) :
    abstractEntropy h (lam^[m]) = extMul (m : ℝ≥0∞) (abstractEntropy h lam) := by
  rcases eq_or_ne m 0 with rfl | hm
  · have hfin : IsFiniteEntropy h := by
      by_contra hinf; exact hlt.ne (abstractEntropy_eq_top_of_not_isFiniteEntropy lam hinf)
    simp only [Function.iterate_zero, Nat.cast_zero]
    rw [abstractEntropy_id_eq_zero_of_isMeet hfin, zero_extMul_of_ne_top hlt.ne]
  · exact abstractEntropy_iterate_eq_extMul_of_pos hlam (Nat.pos_of_ne_zero hm)

/-- Logarithmic law for all `m : ℕ` under standard `ℝ≥0∞` multiplication (`0 * ⊤ = 0`) on a
finite meet entropy space. -/
theorem abstractEntropy_iterate_of_isMeet_of_isFinite [IsCoverSpace C] [IsMeetCoverSpace C]
    {h : C → ℝ≥0∞} [IsEntropyFn h] (hfin : IsFiniteEntropy h) {lam : C → C}
    (hlam : IsLowerMap h h lam) (m : ℕ) :
    abstractEntropy h (lam^[m]) = (m : ℝ≥0∞) * abstractEntropy h lam := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [Function.iterate_zero, Nat.cast_zero]
    rw [abstractEntropy_id_eq_zero_of_isMeet hfin, zero_mul]
  · exact abstractEntropy_iterate_of_pos hlam (Nat.pos_of_ne_zero hm)

/-- Counterexample at `m = 0` under `extMul` (`0 · ⊤ = ⊤`): a finite unital meet entropy space
with an entropy isomorphism `e` satisfying `abstractEntropy h id = 0` and
`abstractEntropy h e = ⊤`, refuting both  and
at `m = 0` under the `0 · ∞ = ∞` convention. -/
theorem exists_isMeetCoverSpace_isEntropyIso_zero_extMul_ne :
    ∃ (C : Type) (_ : PartialOrder C) (_ : CoverMeet C) (_ : CoverOne C)
      (_ : IsCoverSpace C) (_ : IsMeetCoverSpace C) (_ : IsUnitalCoverSpace C)
      (h : C → ℝ≥0∞) (_ : IsEntropyFn h) (e : Equiv.Perm C),
      IsFiniteEntropy h ∧ h 𝟙ᶜ = 0 ∧ IsEntropyIso h h e ∧
      abstractEntropy h id = 0 ∧ abstractEntropy h e = ⊤ ∧
      abstractEntropy h (e^[0]) ≠ extMul 0 (abstractEntropy h e) ∧
      abstractEntropy h ⇑(e ^ (0 : ℤ)) ≠ extMul ((0 : ℤ).natAbs : ℝ≥0∞) (abstractEntropy h e) := by
  let C := (Finset (ℕ × ℤ))ᵒᵈ
  let _instP : PartialOrder C := inferInstance
  let _instM : CoverMeet C := ⟨fun a b ↦ OrderDual.toDual (OrderDual.ofDual a ∪ OrderDual.ofDual b)⟩
  let _instO : CoverOne C := ⟨OrderDual.toDual ∅⟩
  have _instCS : IsCoverSpace C :=
    ⟨⟨OrderDual.toDual ∅⟩, fun _ _ _ ↦ congrArg OrderDual.toDual (Finset.union_assoc _ _ _),
     fun _ _ ↦ Finset.subset_union_left, fun _ _ ↦ Finset.subset_union_right,
     fun ha hb ↦ Finset.union_subset_union ha hb⟩
  have _instMeet : IsMeetCoverSpace C := ⟨fun ha hb ↦ Finset.union_subset ha hb⟩
  have _instU : IsUnitalCoverSpace C :=
    ⟨fun a ↦ coverEquiv_iff_eq.mpr (congrArg OrderDual.toDual (Finset.empty_union _)),
     fun a ↦ coverEquiv_iff_eq.mpr (congrArg OrderDual.toDual (Finset.union_empty _))⟩
  let h : C → ℝ≥0∞ := fun a ↦ ((OrderDual.ofDual a).card : ℝ≥0∞)
  have _instH : IsEntropyFn h :=
    ⟨fun hab ↦ Nat.cast_le.mpr (Finset.card_le_card hab), fun a b ↦ by
      change (((OrderDual.ofDual a ∪ OrderDual.ofDual b).card : ℕ) : ℝ≥0∞) ≤
        ((OrderDual.ofDual a).card : ℝ≥0∞) + ((OrderDual.ofDual b).card : ℝ≥0∞)
      exact_mod_cast Finset.card_union_le (OrderDual.ofDual a) (OrderDual.ofDual b)⟩
  have hfin : IsFiniteEntropy h := fun _ ↦ ENNReal.natCast_lt_top _
  let σ : Equiv.Perm (ℕ × ℤ) :=
    ⟨fun p ↦ (p.1, p.2 + 1), fun p ↦ (p.1, p.2 - 1), fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
  let e : Equiv.Perm C :=
    { toFun := fun a ↦ OrderDual.toDual ((OrderDual.ofDual a).map σ.toEmbedding)
      invFun := fun a ↦ OrderDual.toDual ((OrderDual.ofDual a).map σ.symm.toEmbedding)
      left_inv := fun a ↦ by
        change OrderDual.toDual
          (((OrderDual.ofDual a).map σ.toEmbedding).map σ.symm.toEmbedding) = a
        rw [Finset.map_map, show σ.toEmbedding.trans σ.symm.toEmbedding =
          Function.Embedding.refl _ by ext ⟨i, j⟩ <;> simp [σ], Finset.map_refl]; rfl
      right_inv := fun a ↦ by
        change OrderDual.toDual
          (((OrderDual.ofDual a).map σ.symm.toEmbedding).map σ.toEmbedding) = a
        rw [Finset.map_map, show σ.symm.toEmbedding.trans σ.toEmbedding =
          Function.Embedding.refl _ by ext ⟨i, j⟩ <;> simp [σ], Finset.map_refl]; rfl }
  have heIso : IsEntropyIso h h e :=
    ⟨⟨fun _ _ hab ↦ Finset.map_subset_map.mpr hab, fun a b ↦
      (congrArg OrderDual.toDual (Finset.map_union (OrderDual.ofDual a) (OrderDual.ofDual b)) :
        e (a ⊓ᶜ b) = e a ⊓ᶜ e b) ▸ coverEquiv_rfl, fun _ ↦ by simp [h, e]⟩,
     ⟨fun _ _ hab ↦ Finset.map_subset_map.mpr hab, fun a b ↦
      (congrArg OrderDual.toDual (Finset.map_union (OrderDual.ofDual a) (OrderDual.ofDual b)) :
        e.symm (a ⊓ᶜ b) = e.symm a ⊓ᶜ e.symm b) ▸ coverEquiv_rfl, fun _ ↦ by simp [h, e]⟩⟩
  have hid0 : abstractEntropy h id = 0 := abstractEntropy_id_eq_zero_of_isMeet hfin
  have heTop : abstractEntropy h e = ⊤ := eq_top_of_forall_natCast_le fun K ↦ by
    let α : C := OrderDual.toDual ((Finset.range K) ×ˢ ({(0 : ℤ)} : Finset ℤ))
    have hmem : ∀ k : ℕ, ∀ i < K, (i, (k : ℤ)) ∈ OrderDual.ofDual ((⇑e)^[k] α) := fun k ↦ by
      induction k with
      | zero => exact fun i hi ↦
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_singleton_self 0⟩
      | succ k ih =>
        intro i hi; rw [Function.iterate_succ_apply']
        rw [show (i, ((k + 1 : ℕ) : ℤ)) = σ (i, (k : ℤ)) by simp [σ, Nat.cast_add]]
        exact Finset.mem_map.mpr ⟨(i, (k : ℤ)), ih i hi, rfl⟩
    refine le_trans ?_ (relEntropy_le_abstractEntropy h e α)
    rw [relEntropy_def]
    refine le_trans (by rw [Filter.limsup_const]) (Filter.limsup_le_limsup
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩))
    let emb : ℕ × ℕ ↪ ℕ × ℤ :=
      ⟨fun p ↦ (p.1, (p.2 : ℤ)), fun ⟨_, _⟩ ⟨_, _⟩ hEq ↦ by
        simp only [Prod.mk.injEq, Nat.cast_inj] at hEq; exact Prod.ext hEq.1 hEq.2⟩
    let S : Finset (ℕ × ℤ) := ((Finset.range K) ×ˢ (Finset.range n)).map emb
    have hSsub : S ⊆ OrderDual.ofDual (dynCover e α 0 (n - 1)) := fun x hx ↦ by
      obtain ⟨⟨i, k⟩, hik, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨hi, hk⟩ := Finset.mem_product.mp hik
      have hklt : k < n := Finset.mem_range.mp hk
      exact dynCover_le_of_mem e α (Nat.zero_le k) (by omega) (hmem k i (Finset.mem_range.mp hi))
    have hmul : (K : ℝ≥0∞) * (n : ℝ≥0∞) ≤ h (dynCover e α 0 (n - 1)) := by
      have hcard : K * n ≤ (OrderDual.ofDual (dynCover e α 0 (n - 1))).card := by
        simpa [S] using Finset.card_le_card hSsub
      simpa [h, Nat.cast_mul] using (Nat.cast_le (α := ℝ≥0∞)).mpr hcard
    calc (K : ℝ≥0∞) = (K : ℝ≥0∞) * (n : ℝ≥0∞) / (n : ℝ≥0∞) :=
          (ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr (by omega))
            (ENNReal.natCast_ne_top n)).symm
      _ ≤ h (dynCover e α 0 (n - 1)) / (n : ℝ≥0∞) := ENNReal.div_le_div_right hmul _
  refine ⟨C, _instP, _instM, _instO, _instCS, _instMeet, _instU, h, _instH, e, hfin,
    by change (((∅ : Finset (ℕ × ℤ)).card : ℕ) : ℝ≥0∞) = 0; simp, heIso, hid0, heTop, ?_, ?_⟩
  · rw [Function.iterate_zero, hid0, heTop, zero_extMul_top]; exact ENNReal.zero_ne_top
  · rw [zpow_zero, Equiv.Perm.coe_one, hid0, heTop]; simp

/-- Counterexample at `m = 0` on a non-meet finite commutative entropy space: `abstractEntropy h id
= ⊤` while a constant lower morphism `lam` has `abstractEntropy h lam = 0`, refuting
`h(lam^0) = 0 · h(lam)` under both `extMul` and standard `ℝ≥0∞` multiplication. -/
theorem exists_isCommCoverSpace_isLowerMorphism_id_top_entropy_zero :
    ∃ (C : Type) (_ : PartialOrder C) (_ : CoverMeet C) (_ : CoverOne C)
      (_ : IsCoverSpace C) (_ : IsCommCoverSpace C) (_ : IsUnitalCoverSpace C)
      (h : C → ℝ≥0∞) (_ : IsEntropyFn h) (lam : C → C),
      IsFiniteEntropy h ∧ h 𝟙ᶜ = 0 ∧ IsLowerMorphism h h lam ∧
      abstractEntropy h id = ⊤ ∧ abstractEntropy h lam = 0 ∧
      abstractEntropy h (lam^[0]) ≠ extMul 0 (abstractEntropy h lam) ∧
      abstractEntropy h (lam^[0]) ≠ (0 : ℝ≥0∞) * abstractEntropy h lam := by
  let C := ℕᵒᵈ
  let _instP : PartialOrder C := inferInstance
  let _instM : CoverMeet C := ⟨fun a b ↦ OrderDual.toDual (OrderDual.ofDual a + OrderDual.ofDual b)⟩
  let _instO : CoverOne C := ⟨OrderDual.toDual 0⟩
  have _instCS : IsCoverSpace C :=
    ⟨⟨OrderDual.toDual 0⟩, fun _ _ _ ↦ congrArg OrderDual.toDual (add_assoc _ _ _),
     fun _ _ ↦ Nat.le_add_right _ _, fun _ _ ↦ Nat.le_add_left _ _,
     fun ha hb ↦ Nat.add_le_add ha hb⟩
  have _instComm : IsCommCoverSpace C :=
    ⟨fun a b ↦ coverEquiv_iff_eq.mpr (congrArg OrderDual.toDual (add_comm _ _))⟩
  have _instU : IsUnitalCoverSpace C :=
    ⟨fun a ↦ coverEquiv_iff_eq.mpr (congrArg OrderDual.toDual (zero_add _)),
     fun a ↦ coverEquiv_iff_eq.mpr (congrArg OrderDual.toDual (add_zero _))⟩
  let h : C → ℝ≥0∞ := fun a ↦ ((OrderDual.ofDual a : ℕ) : ℝ≥0∞)
  have _instH : IsEntropyFn h :=
    ⟨fun hab ↦ Nat.cast_le.mpr hab, fun a b ↦ by
      change (((OrderDual.ofDual a + OrderDual.ofDual b : ℕ) : ℝ≥0∞)) ≤
        ((OrderDual.ofDual a : ℕ) : ℝ≥0∞) + ((OrderDual.ofDual b : ℕ) : ℝ≥0∞)
      rw [Nat.cast_add]⟩
  have hfin : IsFiniteEntropy h := fun _ ↦ ENNReal.natCast_lt_top _
  let lam : C → C := fun _ ↦ OrderDual.toDual 0
  have hlam : IsLowerMorphism h h lam :=
    ⟨fun _ _ _ ↦ le_rfl, fun a b ↦
      let heq : lam (a ⊓ᶜ b) = lam a ⊓ᶜ lam b := congrArg OrderDual.toDual (add_zero 0).symm
      ⟨heq.le, heq.ge⟩, fun _ ↦ by simp [h, lam]⟩
  have hidTop : abstractEntropy h id = ⊤ := eq_top_of_forall_natCast_le fun K ↦ by
    have hdyn : ∀ k : ℕ, OrderDual.ofDual (dynCover id (OrderDual.toDual K) 0 k) = (k + 1) * K :=
      fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [dynCover_succ_right id _ (Nat.zero_le k)]; simp only [Function.iterate_id, id_eq]
          change OrderDual.ofDual (dynCover id (OrderDual.toDual K) 0 k) + K = (k + 1 + 1) * K
          rw [ih]; ring
    have hK_eq : relEntropy h id (OrderDual.toDual K) = (K : ℝ≥0∞) := by
      rw [relEntropy_def]
      have hcon : (fun n : ℕ ↦ h (dynCover id (OrderDual.toDual K) 0 (n - 1)) / (n : ℝ≥0∞))
          =ᶠ[Filter.atTop] fun _ ↦ (K : ℝ≥0∞) :=
        Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
          dsimp only
          rw [show h (dynCover id (OrderDual.toDual K) 0 (n - 1)) = ((n * K : ℕ) : ℝ≥0∞) by
            simp [h, hdyn, Nat.sub_add_cancel hn], Nat.cast_mul, mul_comm,
            ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr (by omega))
              (ENNReal.natCast_ne_top n)]⟩
      rw [Filter.limsup_congr hcon, Filter.limsup_const]
    exact hK_eq.ge.trans (relEntropy_le_abstractEntropy h id (OrderDual.toDual K))
  have hlam0 : abstractEntropy h lam = 0 := by
    rw [abstractEntropy_def]
    refine le_antisymm (iSup_le fun α ↦ ?_) bot_le
    have hdyn : ∀ k : ℕ, dynCover lam α 0 k = α := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [dynCover_succ_right lam α (Nat.zero_le k), ih, Function.iterate_succ_apply']
        exact congrArg OrderDual.toDual (add_zero (OrderDual.ofDual α))
    exact ((tendsto_const_div_nat_zero (hfin α).ne).congr fun n ↦ by rw [hdyn]).limsup_eq.le
  refine ⟨C, _instP, _instM, _instO, _instCS, _instComm, _instU, h, _instH, lam, hfin,
    by change ((0 : ℕ) : ℝ≥0∞) = 0; simp, hlam, hidTop, hlam0, ?_, ?_⟩
  · rw [Function.iterate_zero, hidTop, hlam0, zero_extMul_of_ne_top ENNReal.zero_ne_top]
    exact ENNReal.top_ne_zero
  · rw [Function.iterate_zero, hidTop, hlam0, mul_zero]; exact ENNReal.top_ne_zero

/-- Bilateral convergence formula for entropy isomorphisms. -/
theorem tendsto_relEntropy_zDynCover [IsCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h]
    {e : Equiv.Perm C} (he : IsEntropyIso h h e) (α : C) :
    Filter.Tendsto
      (fun n : ℕ ↦ h (zDynCover e α (-(n : ℤ)) (n : ℤ)) / ((2 * n + 1 : ℕ) : ℝ≥0∞))
      Filter.atTop (𝓝 (relEntropy h e α)) := by
  refine (tendsto_div_two_mul_add_one
    (tendsto_relEntropy_of_isLowerMap he.1.toIsLowerMorphism.toIsLowerMap α)).congr fun n ↦ ?_
  have heq : h (zDynCover e α (-(n : ℤ)) (n : ℤ)) = h (dynCover e α 0 (2 * n)) := by
    rw [IsEntropyFn.eq_of_coverEquiv (h := h) (zDynCover_symm_shift he.2.toIsCoverMorphism α n)]
    exact (he.zpow (-(n : ℤ))).1.2.2 (dynCover e α 0 (2 * n))
  rw [Nat.add_sub_cancel, heq]

/-- Relative entropy of an entropy automorphism equals that of its inverse on a commutative
entropy space. -/
theorem relEntropy_symm_eq [IsCoverSpace C] [IsCommCoverSpace C] {h : C → ℝ≥0∞} [IsEntropyFn h]
    {e : Equiv.Perm C} (he : IsEntropyIso h h e) (α : C) :
    relEntropy h e α = relEntropy h e.symm α := by
  have hcon : (fun n : ℕ ↦ h (zDynCover e α (-(n : ℤ)) (n : ℤ)) / ((2 * n + 1 : ℕ) : ℝ≥0∞)) =
      fun n : ℕ ↦ h (zDynCover e.symm α (-(n : ℤ)) (n : ℤ)) / ((2 * n + 1 : ℕ) : ℝ≥0∞) := by
    funext n; rw [IsEntropyFn.eq_of_coverEquiv (h := h) (zDynCover_inv_equiv e α n)]; rfl
  exact tendsto_nhds_unique (tendsto_relEntropy_zDynCover he α)
    (hcon ▸ tendsto_relEntropy_zDynCover he.symm α)

/-- Abstract entropy of an entropy automorphism equals that of its inverse on a commutative
entropy space. -/
theorem abstractEntropy_symm_eq [IsCoverSpace C] [IsCommCoverSpace C] {h : C → ℝ≥0∞}
    [IsEntropyFn h] {e : Equiv.Perm C} (he : IsEntropyIso h h e) :
    abstractEntropy h e = abstractEntropy h e.symm := by
  simp only [abstractEntropy_def, relEntropy_symm_eq he]

/-- Logarithmic law for nonzero integer powers of an entropy automorphism on a commutative
entropy space. -/
theorem abstractEntropy_zpow_of_ne_zero [IsCoverSpace C] [IsCommCoverSpace C] {h : C → ℝ≥0∞}
    [IsEntropyFn h] {e : Equiv.Perm C} (he : IsEntropyIso h h e) {m : ℤ} (hm : m ≠ 0) :
    abstractEntropy h ⇑(e ^ m) = (m.natAbs : ℝ≥0∞) * abstractEntropy h e := by
  cases m with
  | ofNat k =>
    change abstractEntropy h ⇑(e ^ k) = (k : ℝ≥0∞) * abstractEntropy h e
    rw [Equiv.Perm.coe_pow]
    exact abstractEntropy_iterate_of_pos he.1.toIsLowerMorphism.toIsLowerMap
      (Nat.pos_of_ne_zero (by simpa using hm))
  | negSucc k =>
    have hcoe : (⇑(e ^ Int.negSucc k) : C → C) = (⇑e.symm)^[k + 1] := by
      rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; rfl
    rw [hcoe, Int.natAbs_negSucc,
      abstractEntropy_iterate_of_pos he.2.toIsLowerMorphism.toIsLowerMap (Nat.succ_pos k),
      abstractEntropy_symm_eq he]

/-- Extended-multiplication form of `abstractEntropy_zpow_of_ne_zero`. -/
theorem abstractEntropy_zpow_eq_extMul_of_ne_zero [IsCoverSpace C] [IsCommCoverSpace C]
    {h : C → ℝ≥0∞} [IsEntropyFn h] {e : Equiv.Perm C} (he : IsEntropyIso h h e)
    {m : ℤ} (hm : m ≠ 0) :
    abstractEntropy h ⇑(e ^ m) = extMul (m.natAbs : ℝ≥0∞) (abstractEntropy h e) := by
  rw [natCast_extMul (Int.natAbs_ne_zero.mpr hm)]; exact abstractEntropy_zpow_of_ne_zero he hm

/-- Logarithmic law for all integer powers of an entropy automorphism under standard `ℝ≥0∞`
multiplication on a finite meet entropy space. -/
theorem abstractEntropy_zpow_of_isMeet_of_isFinite [IsCoverSpace C] [IsMeetCoverSpace C]
    {h : C → ℝ≥0∞} [IsEntropyFn h] (hfin : IsFiniteEntropy h) {e : Equiv.Perm C}
    (he : IsEntropyIso h h e) (m : ℤ) :
    abstractEntropy h ⇑(e ^ m) = (m.natAbs : ℝ≥0∞) * abstractEntropy h e := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zpow_zero, Equiv.Perm.coe_one, abstractEntropy_id_eq_zero_of_isMeet hfin]; simp
  · exact abstractEntropy_zpow_of_ne_zero he hm

/-- Repaired logarithmic law for all integer powers of an entropy automorphism under `extMul` on
a meet cover space when `abstractEntropy h e < ⊤`. -/
theorem abstractEntropy_zpow_eq_extMul_of_lt_top [IsCoverSpace C] [IsMeetCoverSpace C]
    {h : C → ℝ≥0∞} [IsEntropyFn h] {e : Equiv.Perm C} (he : IsEntropyIso h h e)
    (hlt : abstractEntropy h e < ⊤) (m : ℤ) :
    abstractEntropy h ⇑(e ^ m) = extMul (m.natAbs : ℝ≥0∞) (abstractEntropy h e) := by
  rcases eq_or_ne m 0 with rfl | hm
  · have hfin : IsFiniteEntropy h := by
      by_contra hinf; exact hlt.ne (abstractEntropy_eq_top_of_not_isFiniteEntropy e hinf)
    rw [zpow_zero, Equiv.Perm.coe_one, abstractEntropy_id_eq_zero_of_isMeet hfin]
    simpa using (zero_extMul_of_ne_top hlt.ne).symm
  · exact abstractEntropy_zpow_eq_extMul_of_ne_zero he hm

end LogarithmicLaw

/-! ### Comparison of Entropies -/

section Comparison

variable {C₁ C₂ : Type*} [Preorder C₁] [CoverMeet C₁] [Preorder C₂] [CoverMeet C₂]

/-- Relative entropy inequality induced by an upper connection (`(1)`). -/
theorem relEntropy_le_of_isUpperConnection [IsCoverSpace C₂]
    {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} [IsEntropyFn h₂]
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {μ : C₁ → C₂}
    (hμ : IsUpperConnection h₁ h₂ lam₁ lam₂ μ) (hlam₂ : Monotone lam₂) (α : C₁) :
    relEntropy h₁ lam₁ α ≤ relEntropy h₂ lam₂ (μ α) := by
  rw [relEntropy_def, relEntropy_def]
  exact Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ ENNReal.div_le_div_right
    ((hμ.1.2.2 _).trans (IsEntropyFn.anti (hμ.dynCover_le_map hlam₂ α (Nat.zero_le _)))) _)

/-- Relative entropy inequality induced by a lower connection (`(2)`). -/
theorem relEntropy_le_of_isLowerConnection [IsCoverSpace C₂]
    {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} [IsEntropyFn h₂]
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {μ : C₁ → C₂}
    (hμ : IsLowerConnection h₁ h₂ lam₁ lam₂ μ) (hlam₂ : Monotone lam₂) (α : C₁) :
    relEntropy h₂ lam₂ (μ α) ≤ relEntropy h₁ lam₁ α := by
  rw [relEntropy_def, relEntropy_def]
  exact Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ ENNReal.div_le_div_right
    ((IsEntropyFn.anti (hμ.map_dynCover_le hlam₂ α (Nat.zero_le _))).trans (hμ.1.2.2 _)) _)

/-- Relative entropy invariance along a connection (`(3)`). -/
theorem relEntropy_eq_of_isConnection [IsCoverSpace C₂]
    {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} [IsEntropyFn h₂]
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {μ : C₁ → C₂}
    (hμ : IsConnection h₁ h₂ lam₁ lam₂ μ) (hlam₂ : Monotone lam₂) (α : C₁) :
    relEntropy h₁ lam₁ α = relEntropy h₂ lam₂ (μ α) :=
  let ⟨hl, hu⟩ := isConnection_iff_lower_and_upper.mp hμ
  le_antisymm (relEntropy_le_of_isUpperConnection hu hlam₂ α)
    (relEntropy_le_of_isLowerConnection hl hlam₂ α)

/-- Abstract entropy inequality induced by an upper connection (`(1)`). -/
theorem abstractEntropy_le_of_isUpperConnection [IsCoverSpace C₂]
    {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} [IsEntropyFn h₂]
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {μ : C₁ → C₂}
    (hμ : IsUpperConnection h₁ h₂ lam₁ lam₂ μ) (hlam₂ : Monotone lam₂) :
    abstractEntropy h₁ lam₁ ≤ abstractEntropy h₂ lam₂ :=
  iSup_le fun α ↦ (relEntropy_le_of_isUpperConnection hμ hlam₂ α).trans
    (relEntropy_le_abstractEntropy h₂ lam₂ (μ α))

/-- Abstract entropy inequality induced by a cofinal lower connection
(`(2)`). -/
theorem abstractEntropy_le_of_isLowerConnection [IsCoverSpace C₂]
    {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} [IsEntropyFn h₂]
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {μ : C₁ → C₂}
    (hcof : IsCofinalMap μ) (hμ : IsLowerConnection h₁ h₂ lam₁ lam₂ μ) (hlam₂ : Monotone lam₂) :
    abstractEntropy h₂ lam₂ ≤ abstractEntropy h₁ lam₁ := by
  rw [abstractEntropy_eq_iSup_cofinal hlam₂ (isCofinalMap_iff_isCofinalSet_range.mp hcof)]
  refine iSup₂_le fun β hβ ↦ ?_
  obtain ⟨α, rfl⟩ := hβ
  exact (relEntropy_le_of_isLowerConnection hμ hlam₂ α).trans
    (relEntropy_le_abstractEntropy h₁ lam₁ α)

/-- Abstract entropy equality induced by a cofinal connection (`(3)`). -/
theorem abstractEntropy_eq_of_isConnection [IsCoverSpace C₂]
    {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} [IsEntropyFn h₂]
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂} {μ : C₁ → C₂}
    (hcof : IsCofinalMap μ) (hμ : IsConnection h₁ h₂ lam₁ lam₂ μ) (hlam₂ : Monotone lam₂) :
    abstractEntropy h₁ lam₁ = abstractEntropy h₂ lam₂ :=
  let ⟨hl, hu⟩ := isConnection_iff_lower_and_upper.mp hμ
  le_antisymm (abstractEntropy_le_of_isUpperConnection hu hlam₂)
    (abstractEntropy_le_of_isLowerConnection hcof hl hlam₂)

/-- Conjugate maps have equal abstract entropy (`(4)`). -/
theorem abstractEntropy_eq_of_areConjugate [IsCoverSpace C₂]
    {h₁ : C₁ → ℝ≥0∞} {h₂ : C₂ → ℝ≥0∞} [IsEntropyFn h₂]
    {lam₁ : C₁ → C₁} {lam₂ : C₂ → C₂}
    (hconj : AreConjugate h₁ h₂ lam₁ lam₂) (hlam₂ : Monotone lam₂) :
    abstractEntropy h₁ lam₁ = abstractEntropy h₂ lam₂ :=
  let ⟨e, he⟩ := hconj
  abstractEntropy_eq_of_isConnection (isCofinalMap_of_surjective e.surjective)
    ⟨he.1.1, he.2⟩ hlam₂

end Comparison

end Papers.arxiv_2203_10394
