module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Siddhartha Jain, "Communication
   Complexity of Collision", arXiv:2208.00029, https://arxiv.org/abs/2208.00029. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00029.Defs
public import Papers.arxiv_2208_00029.Regular
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Unfolding Reduction from `Col_N ∘ g` to `BiCol_{N^{2k}}`

Formalization of Claim 9 (`lem:0`–`lem:3`, `collision.tex:306-324`) and Theorem 8
(`thm:reduction2dec`, `collision.tex:273-333`) of Mika Göös and Siddhartha Jain,
*Communication Complexity of Collision* (`arXiv:2208.00029`).

Given a regular gadget `g : {0, 1}^k × {0, 1}^k → {0, 1}` with symmetry group
`S ≤ Perm({0, 1}^k) × Perm({0, 1}^k)` of size `2^(2k - 1)`, the unfolding map expands each
coordinate-input `(a, b) ∈ ({0, 1}^k)^n × ({0, 1}^k)^n` into the list of `N^(2k - 1)` pairs
obtained by applying every tuple of symmetries `(s₁, …, s_n) ∈ S^n` coordinatewise. Concatenating
the unfoldings of all `N` entries produces an input to `BiCol_{N^{2k}}` by a rectangular
reduction.

## Main definitions

* `Papers.arxiv_2208_00029.unfoldAlice`, `Papers.arxiv_2208_00029.unfoldBob`,
  `Papers.arxiv_2208_00029.unfold`: the unfolding map `Unfold(a, b)` (`collision.tex:292-301`).
* `Papers.arxiv_2208_00029.setUnfold`: the image set `SetUnfold(a, b)` (`collision.tex:304`).

## Main results

* `Papers.arxiv_2208_00029.setUnfold_eq_preimage` (Claim 9(i), `lem:0`, `collision.tex:310`).
* `Papers.arxiv_2208_00029.unfold_injective` (Claim 9(ii), `lem:1`, `collision.tex:312`).
* `Papers.arxiv_2208_00029.disjoint_setUnfold_of_ne` (Claim 9(iii), `lem:2`, `collision.tex:314`).
* `Papers.arxiv_2208_00029.setUnfold_eq_of_eq` (Claim 9(iv), `lem:3`, `collision.tex:316`).
* `Papers.arxiv_2208_00029.col_compose_rectangularReduces_biCol`:
  Theorem 8 (`thm:reduction2dec`, `collision.tex:273-279`), `Col_N ∘ g ≤ BiCol_{N^{2k}}`.
-/

public section

namespace Papers.arxiv_2208_00029

open Cslib Finset

/-! ### Unfolding a single `g^n` input (`collision.tex:292-305`) -/

section UnfoldDef

variable {α : Type*} {n : ℕ}

/-- Alice's half of the `I`-th unfolded entry: applying the Alice-components of `I : Fin n → S`
coordinatewise to `a : Fin n → α` (`collision.tex:299`). -/
@[expose] def unfoldAlice {S : Subgroup (Equiv.Perm α × Equiv.Perm α)}
    (a : Fin n → α) (I : Fin n → S) : Fin n → α :=
  fun i => (I i).1.1 (a i)

/-- Bob's half of the `I`-th unfolded entry: applying the Bob-components of `I : Fin n → S`
coordinatewise to `b : Fin n → α` (`collision.tex:299`). -/
@[expose] def unfoldBob {S : Subgroup (Equiv.Perm α × Equiv.Perm α)}
    (b : Fin n → α) (I : Fin n → S) : Fin n → α :=
  fun i => (I i).1.2 (b i)

/-- The unfolded list `Unfold(a, b)` indexed by `I : Fin n → S` (`collision.tex:297-301`). -/
@[expose] def unfold {S : Subgroup (Equiv.Perm α × Equiv.Perm α)}
    (a b : Fin n → α) (I : Fin n → S) : (Fin n → α) × (Fin n → α) :=
  (unfoldAlice a I, unfoldBob b I)

/-- The set `SetUnfold(a, b)` of pairs appearing in `Unfold(a, b)` (`collision.tex:304`). -/
@[expose] def setUnfold {S : Subgroup (Equiv.Perm α × Equiv.Perm α)}
    (a b : Fin n → α) : Set ((Fin n → α) × (Fin n → α)) :=
  Set.range (unfold (S := S) a b)

/-- Coordinatewise application of `g` to a pair of `n`-tuples `g^n(a, b)`. -/
@[expose] def gadgetPow (g : α → α → Bool) (a b : Fin n → α) : BitString n :=
  fun i => g (a i) (b i)

/-! ### Claim 9 (`lem:0`–`lem:3`, `collision.tex:306-324`) -/

variable {g : α → α → Bool} {S : Subgroup (Equiv.Perm α × Equiv.Perm α)}

/-- **Claim 9(i)** (`lem:0`, `collision.tex:309-310`): `SetUnfold(a, b)` equals the preimage
`(g^n)⁻¹(g^n(a, b))`, i.e., the set of pairs `(a', b')` with `g(a'_i, b'_i) = g(a_i, b_i)` for all
`i`. -/
theorem setUnfold_eq_preimage
    (hpres : ∀ s ∈ S, ∀ x y, g (s.1 x) (s.2 y) = g x y)
    (hreg : ∀ b : Bool, ∀ x₁ y₁ x₂ y₂, g x₁ y₁ = b → g x₂ y₂ = b →
      ∃! s : S, s.1.1 x₁ = x₂ ∧ s.1.2 y₁ = y₂)
    (a b : Fin n → α) :
    setUnfold (S := S) a b = {p | gadgetPow g p.1 p.2 = gadgetPow g a b} := by
  ext ⟨a', b'⟩
  simp only [setUnfold, Set.mem_range, Set.mem_ofPred_eq, unfold, Prod.mk.injEq]
  constructor
  · rintro ⟨I, rfl, rfl⟩
    funext i
    exact hpres (I i).1 (I i).2 (a i) (b i)
  · intro h
    have hex : ∀ i : Fin n, ∃ s : S, s.1.1 (a i) = a' i ∧ s.1.2 (b i) = b' i := fun i =>
      let ⟨s, hs, _⟩ := hreg (g (a i) (b i)) (a i) (b i) (a' i) (b' i) rfl (congrFun h i)
      ⟨s, hs⟩
    choose I hI using hex
    exact ⟨I, funext fun i => (hI i).1, funext fun i => (hI i).2⟩

/-- **Claim 9(ii)** (`lem:1`, `collision.tex:311-312`): all pairs in `Unfold(a, b)` are distinct. -/
theorem unfold_injective
    (hpres : ∀ s ∈ S, ∀ x y, g (s.1 x) (s.2 y) = g x y)
    (hreg : ∀ b : Bool, ∀ x₁ y₁ x₂ y₂, g x₁ y₁ = b → g x₂ y₂ = b →
      ∃! s : S, s.1.1 x₁ = x₂ ∧ s.1.2 y₁ = y₂)
    (a b : Fin n → α) :
    Function.Injective (unfold (S := S) a b) := by
  intro I₁ I₂ h
  funext i
  have h1 : (I₁ i).1.1 (a i) = (I₂ i).1.1 (a i) := congrFun (congrArg Prod.fst h) i
  have h2 : (I₁ i).1.2 (b i) = (I₂ i).1.2 (b i) := congrFun (congrArg Prod.snd h) i
  obtain ⟨s, -, huniq⟩ := hreg (g (a i) (b i)) (a i) (b i)
    ((I₂ i).1.1 (a i)) ((I₂ i).1.2 (b i)) rfl (hpres (I₂ i).1 (I₂ i).2 (a i) (b i))
  exact (huniq (I₁ i) ⟨h1, h2⟩).trans (huniq (I₂ i) ⟨rfl, rfl⟩).symm

/-- **Claim 9(iii)** (`lem:2`, `collision.tex:313-314`): if `g^n(a, b) ≠ g^n(a', b')`, then
`SetUnfold(a, b)` and `SetUnfold(a', b')` are disjoint. -/
theorem disjoint_setUnfold_of_ne
    (hpres : ∀ s ∈ S, ∀ x y, g (s.1 x) (s.2 y) = g x y)
    (hreg : ∀ b : Bool, ∀ x₁ y₁ x₂ y₂, g x₁ y₁ = b → g x₂ y₂ = b →
      ∃! s : S, s.1.1 x₁ = x₂ ∧ s.1.2 y₁ = y₂)
    {a b a' b' : Fin n → α} (hne : gadgetPow g a b ≠ gadgetPow g a' b') :
    Disjoint (setUnfold (S := S) a b) (setUnfold (S := S) a' b') := by
  rw [setUnfold_eq_preimage hpres hreg, setUnfold_eq_preimage hpres hreg, Set.disjoint_left]
  intro p hp₁ hp₂
  exact hne (hp₁.symm.trans hp₂)

/-- **Claim 9(iv)** (`lem:3`, `collision.tex:315-316`): if `g^n(a, b) = g^n(a', b')`, then
`SetUnfold(a, b) = SetUnfold(a', b')`. -/
theorem setUnfold_eq_of_eq
    (hpres : ∀ s ∈ S, ∀ x y, g (s.1 x) (s.2 y) = g x y)
    (hreg : ∀ b : Bool, ∀ x₁ y₁ x₂ y₂, g x₁ y₁ = b → g x₂ y₂ = b →
      ∃! s : S, s.1.1 x₁ = x₂ ∧ s.1.2 y₁ = y₂)
    {a b a' b' : Fin n → α} (heq : gadgetPow g a b = gadgetPow g a' b') :
    setUnfold (S := S) a b = setUnfold (S := S) a' b' := by
  rw [setUnfold_eq_preimage hpres hreg, setUnfold_eq_preimage hpres hreg, heq]

end UnfoldDef

/-! ### Theorem 8 (`thm:reduction2dec`, `collision.tex:273-333`) -/

/-- The multiplicity of every unfolded entry `(j, I)` in the concatenated list
`(Unfold(a⁽¹⁾, b⁽¹⁾), …, Unfold(a⁽ᴺ⁾, b⁽ᴺ⁾))` equals the multiplicity of `z⁽ʲ⁾ = g^n(a⁽ʲ⁾, b⁽ʲ⁾)`
in `(z⁽¹⁾, …, z⁽ᴺ⁾)`. -/
private theorem card_filter_unfold_eq {α : Type*} [DecidableEq α] {N n : ℕ}
    {g : α → α → Bool} {S : Subgroup (Equiv.Perm α × Equiv.Perm α)} [Fintype S]
    (hpres : ∀ s ∈ S, ∀ x y, g (s.1 x) (s.2 y) = g x y)
    (hreg : ∀ b : Bool, ∀ x₁ y₁ x₂ y₂, g x₁ y₁ = b → g x₂ y₂ = b →
      ∃! s : S, s.1.1 x₁ = x₂ ∧ s.1.2 y₁ = y₂)
    (a b : Fin N → Fin n → α) (j₀ : Fin N) (I₀ : Fin n → S) :
    #{p : Fin N × (Fin n → S) | unfold (a p.1) (b p.1) p.2 = unfold (a j₀) (b j₀) I₀} =
      #{j : Fin N | gadgetPow g (a j) (b j) = gadgetPow g (a j₀) (b j₀)} := by
  classical
  refine Finset.card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ h12 => ?_)
    (fun j hj => ?_)
  · have hmem : unfold (a p.1) (b p.1) p.2 = unfold (a j₀) (b j₀) I₀ := (Finset.mem_filter.mp hp).2
    have h1 : unfold (a p.1) (b p.1) p.2 ∈ setUnfold (S := S) (a p.1) (b p.1) := ⟨p.2, rfl⟩
    have h2 : unfold (a j₀) (b j₀) I₀ ∈ setUnfold (S := S) (a j₀) (b j₀) := ⟨I₀, rfl⟩
    rw [setUnfold_eq_preimage hpres hreg] at h1 h2
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, h1.symm.trans (hmem ▸ h2)⟩
  · have hm₁ : unfold (a p₁.1) (b p₁.1) p₁.2 = unfold (a j₀) (b j₀) I₀ :=
      (Finset.mem_filter.mp hp₁).2
    have hm₂ : unfold (a p₂.1) (b p₂.1) p₂.2 = unfold (a j₀) (b j₀) I₀ :=
      (Finset.mem_filter.mp hp₂).2
    cases p₁ with
    | mk j₁ I₁ =>
      cases p₂ with
      | mk j₂ I₂ =>
        dsimp at h12
        subst h12
        have hI : I₁ = I₂ := unfold_injective hpres hreg (a j₁) (b j₁) (hm₁.trans hm₂.symm)
        subst hI
        rfl
  · have hj' : gadgetPow g (a j) (b j) = gadgetPow g (a j₀) (b j₀) := (Finset.mem_filter.mp hj).2
    have hset := setUnfold_eq_of_eq (S := S) hpres hreg hj'
    have hmem : unfold (a j₀) (b j₀) I₀ ∈ setUnfold (S := S) (a j) (b j) :=
      hset ▸ ⟨I₀, rfl⟩
    obtain ⟨I, hI⟩ := hmem
    exact ⟨(j, I), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩, rfl⟩

/-- Reindexing an `ι`-valued list by an equivalence `e : ι' ≃ ι` and postcomposing by an equivalence
`f : κ ≃ κ'` preserves `colFn`. -/
private theorem colFn_comp_equiv {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq κ] [DecidableEq κ'] (e : ι' ≃ ι) (f : κ ≃ κ') (z : ι → κ) :
    colFn (fun i' => f (z (e i'))) = colFn z := by
  have hcard (i' : ι') :
      #{j' : ι' | f (z (e j')) = f (z (e i'))} = #{j : ι | z j = z (e i')} := by
    refine Finset.card_bij (fun j' _ => e j') (fun j' hj' => ?_) (fun _ _ _ _ h => e.injective h)
      (fun j hj => ?_)
    · rw [Finset.mem_filter] at hj' ⊢
      exact ⟨Finset.mem_univ _, f.injective hj'.2⟩
    · rw [Finset.mem_filter] at hj
      exact ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hj.2]⟩,
        e.apply_symm_apply j⟩
  have h1 : IsOneToOne (fun i' => f (z (e i'))) ↔ IsOneToOne z := by
    constructor
    · intro h i
      simpa only [e.apply_symm_apply] using (hcard (e.symm i)).symm.trans (h (e.symm i))
    · intro h i'
      exact (hcard i').trans (h (e i'))
  have h2 : IsTwoToOne (fun i' => f (z (e i'))) ↔ IsTwoToOne z := by
    constructor
    · intro h i
      simpa only [e.apply_symm_apply] using (hcard (e.symm i)).symm.trans (h (e.symm i))
    · intro h i'
      exact (hcard i').trans (h (e i'))
  exact colFn_eq_of_iff h1 h2

/-- **Theorem 8** (`thm:reduction2dec`, `collision.tex:273-333`): for every regular gadget
`g : {0, 1}^k × {0, 1}^k → {0, 1}` (`k ≥ 1`) and every `N = 2^n`, there is a rectangular reduction
`Col_N ∘ g ≤ BiCol_{N^{2k}}` (here `N^{2k} = 2^(2 * (k * n))`). -/
theorem col_compose_rectangularReduces_biCol {k n : ℕ} (hk : 1 ≤ k)
    {g : BitString k → BitString k → Bool} (hg : IsRegular g) :
    RectangularReduces (colCompose g n) (biColFn (k * n)) := by
  classical
  obtain ⟨hsurj, S, hpres, hreg⟩ := hg
  have hcardS : Fintype.card S = 2 ^ (2 * k - 1) :=
    card_subgroup_bitString hk hsurj hpres hreg
  -- Index equivalence `Fin (2 ^ (2 * (k * n))) ≃ Fin (2 ^ n) × (Fin n → S)`.
  have hcardIdx : Fintype.card (Fin (2 ^ (2 * (k * n)))) =
      Fintype.card (Fin (2 ^ n) × (Fin n → S)) := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fin, hcardS, ← pow_mul, ← pow_add]
    congr 1
    have h2k : 1 + (2 * k - 1) = 2 * k := by omega
    calc 2 * (k * n) = 2 * k * n := by ring
      _ = (1 + (2 * k - 1)) * n := by rw [h2k]
      _ = n + (2 * k - 1) * n := by ring
  let eIdx : Fin (2 ^ (2 * (k * n))) ≃ Fin (2 ^ n) × (Fin n → S) :=
    Fintype.equivOfCardEq hcardIdx
  -- Half-number bit-packing equivalence `(Fin n → BitString k) ≃ BitString (k * n)`.
  let eHalf : (Fin n → BitString k) ≃ BitString (k * n) :=
    (Equiv.curry (Fin n) (Fin k) Bool).symm.trans
      (Equiv.arrowCongr (finProdFinEquiv.trans (finCongr (mul_comm n k))) (Equiv.refl Bool))
  -- Alice's and Bob's local reduction maps.
  let mapA : (Fin (2 ^ n) → Fin n → BitString k) → (Fin (2 ^ (2 * (k * n))) → BitString (k * n)) :=
    fun a idx => eHalf (unfoldAlice (a (eIdx idx).1) (eIdx idx).2)
  let mapB : (Fin (2 ^ n) → Fin n → BitString k) → (Fin (2 ^ (2 * (k * n))) → BitString (k * n)) :=
    fun b idx => eHalf (unfoldBob (b (eIdx idx).1) (eIdx idx).2)
  refine ⟨mapA, mapB, fun a b => ?_⟩
  -- Compare `biColFn (k * n) (mapA a) (mapB b)` with `colFn (fun p => unfold (a p.1) (b p.1) p.2)`.
  let ePair : ((Fin n → BitString k) × (Fin n → BitString k)) ≃ BitString (k * n + k * n) :=
    (Equiv.prodCongr eHalf eHalf).trans (Fin.appendEquiv (k * n) (k * n))
  have hconcat : concatHalf (mapA a) (mapB b) =
      fun idx => ePair (unfold (a (eIdx idx).1) (b (eIdx idx).1) (eIdx idx).2) := by
    funext idx
    rfl
  rw [biColFn_apply, hconcat, colFn_comp_equiv eIdx ePair (fun p => unfold (a p.1) (b p.1) p.2)]
  -- Now compare `colCompose g n a b` with `colFn (fun p => unfold (a p.1) (b p.1) p.2)`.
  have h1 : IsOneToOne (gadgetVec g a b) ↔
      IsOneToOne (fun p : Fin (2 ^ n) × (Fin n → S) => unfold (a p.1) (b p.1) p.2) := by
    constructor
    · intro h ⟨j, I⟩
      exact (card_filter_unfold_eq hpres hreg a b j I).trans (h j)
    · intro h j
      have hI : Nonempty (Fin n → S) := ⟨fun _ => ⟨1, S.one_mem⟩⟩
      obtain ⟨I⟩ := hI
      exact (card_filter_unfold_eq hpres hreg a b j I).symm.trans (h (j, I))
  have h2 : IsTwoToOne (gadgetVec g a b) ↔
      IsTwoToOne (fun p : Fin (2 ^ n) × (Fin n → S) => unfold (a p.1) (b p.1) p.2) := by
    constructor
    · intro h ⟨j, I⟩
      exact (card_filter_unfold_eq hpres hreg a b j I).trans (h j)
    · intro h j
      have hI : Nonempty (Fin n → S) := ⟨fun _ => ⟨1, S.one_mem⟩⟩
      obtain ⟨I⟩ := hI
      exact (card_filter_unfold_eq hpres hreg a b j I).symm.trans (h (j, I))
  rw [colCompose_apply]
  exact colFn_eq_of_iff h1 h2

end Papers.arxiv_2208_00029
