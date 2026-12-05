module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Artur Riazanov,
   "Automating OBDD proofs is NP-hard", lipics-mfcs-2022-59, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.59. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_59.DualRail
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Making All Variable Orders Hard (Section 6: Theorem 21 and Corollary 23)

This module formalizes Section 6 of the paper:
- **Theorem 21** (`segerlindPrime`, `segerlindTransform`, `exists_affinePerm_hitting_all`,
  `theorem21_segerlind_obdd`, `theorem21_segerlind_resolution`): Segerlind's order-oblivious
  transformation `𝒯₀` using a 2-independent family of affine permutations over `𝔽_p`, proved via
  an exact pure-integer Chebyshev + union bound.
- **Corollary 23** (`allOrdersTransform`, `corollary23_obdd`, `corollary23_resolution`):
  composing `dualRail` (Lemma 22) and `segerlindTransform` (Theorem 21) so that a resolution
  refutation of size `s` lifts to size `s · O(N^12)` while an `OBDD(∧, weakening)` refutation
  under ANY variable order `σ` restricts to a `π`-OBDD refutation of no greater size.
-/

public section

namespace Papers.lipics_mfcs_2022_59

open Cslib.Logic.PL Cslib.BranchingPrograms
open scoped Finset

/-! ### Part 1: Theorem 21 (Segerlind's Order-Oblivious Transformation `𝒯₀`) -/

section SegerlindTransform

/-- Computable search for the first prime in `[start, start + fuel)`. -/
@[expose] def findPrimeFrom (start : ℕ) : ℕ → ℕ
  | 0 => start
  | fuel + 1 => if Nat.Prime start then start else findPrimeFrom (start + 1) fuel

private theorem findPrimeFrom_spec (start : ℕ) :
    ∀ fuel, (∃ p, start ≤ p ∧ p < start + fuel ∧ Nat.Prime p) →
      let p := findPrimeFrom start fuel
      start ≤ p ∧ p < start + fuel ∧ Nat.Prime p := by
  intro fuel
  induction fuel generalizing start with
  | zero => rintro ⟨p, h1, h2, _⟩; omega
  | succ fuel ih =>
    intro hex
    unfold findPrimeFrom
    by_cases hp : Nat.Prime start
    · dsimp only; rw [ite_eq_left hp]
      exact ⟨le_rfl, by omega, hp⟩
    · dsimp only; rw [ite_eq_right hp]
      have hex' : ∃ p, start + 1 ≤ p ∧ p < (start + 1) + fuel ∧ Nat.Prime p := by
        obtain ⟨p, h1, h2, hpr⟩ := hex
        have hne : p ≠ start := fun h => hp (h ▸ hpr)
        exact ⟨p, by omega, by omega, hpr⟩
      obtain ⟨h1, h2, hpr⟩ := ih (start + 1) hex'
      exact ⟨by omega, by omega, hpr⟩

/-- Computable prime `p` with `4 * max n 1 ^ 3 < p ≤ 8 * max n 1 ^ 3` (via Bertrand's
postulate). -/
@[expose] def segerlindPrime (n : ℕ) : ℕ :=
  let m := max n 1
  findPrimeFrom (4 * m ^ 3 + 1) (4 * m ^ 3)

theorem segerlindPrime_eq (n : ℕ) :
    segerlindPrime n = findPrimeFrom (4 * (max n 1) ^ 3 + 1) (4 * (max n 1) ^ 3) := rfl

theorem segerlindPrime_spec (n : ℕ) :
    let p := segerlindPrime n
    4 * (max n 1) ^ 3 < p ∧ p ≤ 8 * (max n 1) ^ 3 ∧ Nat.Prime p := by
  let m := max n 1
  have hm : 4 * m ^ 3 ≠ 0 := by
    have : 1 ≤ m := le_max_right n 1
    positivity
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * m ^ 3) hm
  have hex : ∃ p, 4 * m ^ 3 + 1 ≤ p ∧ p < (4 * m ^ 3 + 1) + 4 * m ^ 3 ∧ Nat.Prime p :=
    ⟨q, by omega, by omega, hq_prime⟩
  obtain ⟨h1, h2, hpr⟩ := findPrimeFrom_spec (4 * m ^ 3 + 1) (4 * m ^ 3) hex
  dsimp only [segerlindPrime, m] at h1 h2 ⊢
  exact ⟨by omega, by omega, hpr⟩

/-- Affine permutation `h_t(u) = (a * u + b) % p` indexed by `t < p * (p - 1)`, where
`a = t / p + 1 ∈ [1, p - 1]` and `b = t % p ∈ [0, p - 1]`. -/
@[expose] def affinePerm (p t u : ℕ) : ℕ :=
  ((t / p + 1) * u + t % p) % p

/-- Block size `B = p / max n 1` for partitioning `0 .. p - 1` into `n` disjoint blocks of size
`B`. -/
@[expose] def segerlindBlock (n p : ℕ) : ℕ := p / max n 1

theorem segerlindBlock_eq (n p : ℕ) : segerlindBlock n p = p / max n 1 := rfl

/-- Enumerate all functions `f : bs → Fin B` (as `ℕ → ℕ` tables) over a deduplicated list `bs` of
negative-literal variables. -/
@[expose] def enumNegMaps (B : ℕ) : List ℕ → List (ℕ → ℕ)
  | [] => [fun _ => 0]
  | v :: rest =>
    (List.range B).flatMap fun r =>
      (enumNegMaps B rest).map fun f => Function.update f v r

@[simp] theorem enumNegMaps_nil (B : ℕ) : enumNegMaps B [] = [fun _ => 0] := rfl
@[simp] theorem enumNegMaps_cons (B v : ℕ) (rest : List ℕ) :
    enumNegMaps B (v :: rest) =
      (List.range B).flatMap fun r =>
        (enumNegMaps B rest).map fun f => Function.update f v r := rfl

private theorem length_enumNegMaps (B : ℕ) :
    ∀ bs : List ℕ, (enumNegMaps B bs).length = B ^ bs.length
  | [] => by simp [enumNegMaps]
  | v :: rest => by
    simp only [enumNegMaps, List.length_flatMap, List.length_map, length_enumNegMaps B rest,
      List.map_const', List.sum_replicate, smul_eq_mul, List.length_range, List.length_cons,
      pow_succ, Nat.mul_comm]

private theorem mem_enumNegMaps_lt (B : ℕ) :
    ∀ (bs : List ℕ) (f : ℕ → ℕ), f ∈ enumNegMaps B bs → ∀ v ∈ bs, f v < B
  | [], f, hf, v, hv => (List.not_mem_nil hv).elim
  | u :: rest, f, hf, v, hv => by
    obtain ⟨r, hr, hf'⟩ := List.mem_flatMap.1 hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf'
    by_cases hvu : v = u
    · subst hvu; simp [List.mem_range.1 hr]
    · simp only [Function.update_of_ne hvu]
      rcases List.mem_cons.1 hv with rfl | hvr
      · exact (hvu rfl).elim
      · exact mem_enumNegMaps_lt B rest g hg v hvr

private theorem exists_mem_enumNegMaps_agree (B : ℕ) :
    ∀ (bs : List ℕ), bs.Nodup → ∀ (f : ℕ → ℕ), (∀ v ∈ bs, f v < B) →
      ∃ g ∈ enumNegMaps B bs, ∀ v ∈ bs, g v = f v
  | [], _, _, _ => ⟨fun _ => 0, List.mem_cons_self, fun _ h => (List.not_mem_nil h).elim⟩
  | u :: rest, hnd, f, hf => by
    obtain ⟨hu_notin, hnd_rest⟩ := List.nodup_cons.1 hnd
    obtain ⟨g, hg_mem, hg_eq⟩ :=
      exists_mem_enumNegMaps_agree B rest hnd_rest f fun v hv => hf v (List.mem_cons_of_mem _ hv)
    refine ⟨Function.update g u (f u),
      List.mem_flatMap.2 ⟨f u, List.mem_range.2 (hf u List.mem_cons_self),
        List.mem_map.2 ⟨g, hg_mem, rfl⟩⟩, fun v hv => ?_⟩
    rcases List.mem_cons.1 hv with rfl | hvr
    · simp
    · have hne : v ≠ u := fun h => hu_notin (h ▸ hvr)
      simp [Function.update_of_ne hne, hg_eq v hvr]

/-- The single lifted clause of `c` under selector `t < p * (p - 1)` and negative-literal choice
map `f : ℕ → ℕ`. -/
@[expose] def segerlindClause (n p t : ℕ) (c : Clause ℕ) (f : ℕ → ℕ) : Clause ℕ :=
  let B := segerlindBlock n p
  (p + t, false) :: (
    ((c.filter fun l => l.2).flatMap fun l =>
      (List.range B).map fun r => (affinePerm p t (l.1 * B + r), true)) ++
    ((c.filter fun l => !l.2).map fun l => (affinePerm p t (l.1 * B + f l.1), false)))

theorem segerlindClause_eq (n p t : ℕ) (c : Clause ℕ) (f : ℕ → ℕ) :
    segerlindClause n p t c f =
      let B := segerlindBlock n p
      (p + t, false) :: (
        ((c.filter fun l => l.2).flatMap fun l =>
          (List.range B).map fun r => (affinePerm p t (l.1 * B + r), true)) ++
        ((c.filter fun l => !l.2).map fun l => (affinePerm p t (l.1 * B + f l.1), false))) := rfl

/-- All lifted clauses for a single clause `c` under selector `t`. -/
@[expose] def segerlindLiftClause (n p t : ℕ) (c : Clause ℕ) : CNF ℕ :=
  let B := segerlindBlock n p
  let negVars := ((c.filter fun l => !l.2).map Prod.fst).dedup
  (enumNegMaps B negVars).map fun f => segerlindClause n p t c f

theorem segerlindLiftClause_eq (n p t : ℕ) (c : Clause ℕ) :
    segerlindLiftClause n p t c =
      (enumNegMaps (segerlindBlock n p) (((c.filter fun l => !l.2).map Prod.fst).dedup)).map
        fun f => segerlindClause n p t c f := rfl

/-- **Theorem 21 transformation `𝒯₀`**: given `n` (variable bound) and CNF `φ`, computes the prime
`p = segerlindPrime n` and outputs the selector clause `⋁_{t < p*(p-1)} s_t` followed by the
lifted clauses `segerlindLiftClause n p t c` for all `t < p * (p - 1)` and `c ∈ φ`. -/
@[expose] def segerlindTransform (n : ℕ) (φ : CNF ℕ) : CNF ℕ :=
  let p := segerlindPrime n
  let K := p * (p - 1)
  let selClause : Clause ℕ := (List.range K).map fun t => (p + t, true)
  selClause :: (List.range K).flatMap fun t => φ.flatMap fun c => segerlindLiftClause n p t c

theorem segerlindTransform_eq (n : ℕ) (φ : CNF ℕ) :
    segerlindTransform n φ =
      let p := segerlindPrime n
      let K := p * (p - 1)
      ((List.range K).map fun t => (p + t, true)) ::
        (List.range K).flatMap fun t => φ.flatMap fun c => segerlindLiftClause n p t c := rfl

/-! #### 2-Independent Affine Permutation Lemma (Exact Integer Chebyshev + Union Bound) -/

/-- Exact integer Chebyshev + union bound: for a prime `p` with `n * p < B^2` (`B = p / n ≥ 1`)
and any `n` target subsets `I : Fin n → Finset (Fin p)` each of size `B`, there exists an affine
permutation index `t < p * (p - 1)` whose image of block `S_i` hits `I i` for every `i : Fin n`. -/
theorem exists_affinePerm_hitting_all {n p : ℕ} (hn : 1 ≤ n) (hp : Nat.Prime p)
    (hnp : n * p < (p / n) ^ 2)
    (I : Fin n → Finset (Fin p)) (hIcard : ∀ i : Fin n, #(I i) = p / n) :
    ∃ t < p * (p - 1), ∀ i : Fin n, ∃ r < p / n,
      (⟨affinePerm p t (i.val * (p / n) + r), Nat.mod_lt _ hp.pos⟩ : Fin p) ∈ I i := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let B := p / n
  have hBpos : 1 ≤ B := by
    by_contra h0
    have hB0 : p / n = 0 := Nat.eq_zero_of_not_pos fun h => h0 h
    rw [hB0, zero_pow (by decide)] at hnp
    have : 0 < n * p := Nat.mul_pos hn hp.pos
    omega
  have hBle : B ≤ p := Nat.div_le_self p n
  have hp2 : 2 ≤ p := hp.two_le
  -- Work over `ZMod p` (identified with `Fin p` via `ZMod.val`).
  let Ω : Finset (ZMod p × ZMod p) := Finset.univ.filter fun ω => ω.1 ≠ 0
  have hnz_card : #(Finset.univ.filter fun a : ZMod p => a ≠ 0) = p - 1 := by
    have h0 : Finset.univ.filter (fun a : ZMod p => a ≠ 0) = Finset.univ.erase (0 : ZMod p) := by
      ext a; simp
    rw [h0, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hΩ_card : #Ω = p * (p - 1) := by
    have heq : Ω = (Finset.univ.filter fun a : ZMod p => a ≠ 0) ×ˢ
        (Finset.univ : Finset (ZMod p)) := by
      ext ⟨a, b⟩; simp [Ω]
    rw [heq, Finset.card_product, Finset.card_univ, ZMod.card, hnz_card, Nat.mul_comm]
  -- Helper: convert `I i : Finset (Fin p)` into a `Finset (ZMod p)` of the same cardinality `B`.
  let toZ (x : Fin p) : ZMod p := (x.val : ZMod p)
  have htoZ_inj : Function.Injective toZ := by
    intro x y hxy
    have hx : (toZ x).val = x.val := ZMod.val_natCast_of_lt x.isLt
    have hy : (toZ y).val = y.val := ZMod.val_natCast_of_lt y.isLt
    exact Fin.ext (by rw [← hx, ← hy, hxy])
  -- First and second moment bounds for any `S, T : Finset (ZMod p)` of cardinality `B`.
  have hcheb : ∀ (S T : Finset (ZMod p)), #S = B → #T = B →
      (#(Ω.filter fun ω => (S.filter fun u => ω.1 * u + ω.2 ∈ T).card = 0) : ℤ) * (B : ℤ) ^ 2 ≤
        (p : ℤ) * ((p : ℤ) - B) ^ 2 := by
    intro S T hSc hTc
    let X (ω : ZMod p × ZMod p) : ℕ := #(S.filter fun u => ω.1 * u + ω.2 ∈ T)
    have hpoint : ∀ u : ZMod p, #(Ω.filter fun ω => ω.1 * u + ω.2 ∈ T) = (p - 1) * B := by
      intro u
      let φ : (ZMod p × ZMod p) → (ZMod p × ZMod p) := fun ω => (ω.1, ω.1 * u + ω.2)
      have hbij : Finset.image φ (Ω.filter fun ω => ω.1 * u + ω.2 ∈ T) =
          (Finset.univ.filter fun a : ZMod p => a ≠ 0) ×ˢ T := by
        ext ⟨a, y⟩
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_product, Ω, φ]
        constructor
        · rintro ⟨⟨a', b'⟩, ⟨ha', hy'⟩, hpair⟩
          have ha : a' = a := congrArg Prod.fst hpair
          have hy : a' * u + b' = y := congrArg Prod.snd hpair
          exact ⟨ha ▸ ha', hy ▸ hy'⟩
        · rintro ⟨ha, hy⟩
          exact ⟨(a, y - a * u), ⟨ha, by simpa [add_sub_cancel] using hy⟩,
            Prod.ext rfl (by ring)⟩
      have hinj : Set.InjOn φ (Ω.filter fun ω => ω.1 * u + ω.2 ∈ T) := by
        intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
        have ha : a₁ = a₂ := congrArg Prod.fst heq
        have hb : a₁ * u + b₁ = a₂ * u + b₂ := congrArg Prod.snd heq
        subst ha
        exact Prod.ext rfl (add_left_cancel hb)
      rw [← Finset.card_image_of_injOn hinj, hbij, Finset.card_product, hTc, hnz_card]
    -- 1. First moment: `∑ ω ∈ Ω, X ω = (p - 1) * B ^ 2`.
    have h1 : ∑ ω ∈ Ω, X ω = (p - 1) * B ^ 2 := by
      have hswap : ∑ ω ∈ Ω, X ω = ∑ u ∈ S, #(Ω.filter fun ω => ω.1 * u + ω.2 ∈ T) := by
        simp only [X, Finset.card_filter]
        rw [Finset.sum_comm]
      rw [hswap]
      simp [hpoint, hSc, sq]
      ring
    -- 2. Second moment: `∑ ω ∈ Ω, (X ω) ^ 2 = (p - 1) * B ^ 2 + B ^ 2 * (B - 1) ^ 2`.
    have h2 : ∑ ω ∈ Ω, (X ω) ^ 2 = (p - 1) * B ^ 2 + B ^ 2 * (B - 1) ^ 2 := by
      have hsq : ∀ ω, (X ω) ^ 2 = ∑ u ∈ S, ∑ v ∈ S,
          if ω.1 * u + ω.2 ∈ T ∧ ω.1 * v + ω.2 ∈ T then 1 else 0 := by
        intro ω
        simp only [X, sq, Finset.card_filter, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        by_cases h1 : ω.1 * u + ω.2 ∈ T <;> by_cases h2 : ω.1 * v + ω.2 ∈ T <;> simp [h1, h2]
      have hswap : ∑ ω ∈ Ω, (X ω) ^ 2 =
          ∑ u ∈ S, ∑ v ∈ S, #(Ω.filter fun ω => ω.1 * u + ω.2 ∈ T ∧ ω.1 * v + ω.2 ∈ T) := by
        simp_rw [hsq]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.card_filter]
      rw [hswap]
      have hdiag : ∀ u : ZMod p,
          #(Ω.filter fun ω => ω.1 * u + ω.2 ∈ T ∧ ω.1 * u + ω.2 ∈ T) = (p - 1) * B := by
        intro u
        have heq : (Ω.filter fun ω => ω.1 * u + ω.2 ∈ T ∧ ω.1 * u + ω.2 ∈ T) =
            (Ω.filter fun ω => ω.1 * u + ω.2 ∈ T) := by ext ω; simp
        rw [heq, hpoint u]
      have hoff : ∀ u v : ZMod p, u ≠ v →
          #(Ω.filter fun ω => ω.1 * u + ω.2 ∈ T ∧ ω.1 * v + ω.2 ∈ T) = B * (B - 1) := by
        intro u v huv
        let φ : (ZMod p × ZMod p) → (ZMod p × ZMod p) :=
          fun ω => (ω.1 * u + ω.2, ω.1 * v + ω.2)
        have hbij : Finset.image φ
            (Ω.filter fun ω => ω.1 * u + ω.2 ∈ T ∧ ω.1 * v + ω.2 ∈ T) =
            (T ×ˢ T).filter fun xy => xy.1 ≠ xy.2 := by
          ext ⟨y₁, y₂⟩
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and, Ω, φ]
          constructor
          · rintro ⟨⟨a, b⟩, ⟨ha, hy₁, hy₂⟩, hpair⟩
            have h1 : a * u + b = y₁ := congrArg Prod.fst hpair
            have h2 : a * v + b = y₂ := congrArg Prod.snd hpair
            refine ⟨⟨h1 ▸ hy₁, h2 ▸ hy₂⟩, fun heq => ?_⟩
            have hmul : a * (u - v) = 0 := by
              calc a * (u - v) = (a * u + b) - (a * v + b) := by ring
                _ = y₁ - y₂ := by rw [h1, h2]
                _ = 0 := sub_eq_zero.2 heq
            rcases mul_eq_zero.1 hmul with ha0 | huv0
            · exact ha ha0
            · exact huv (sub_eq_zero.1 huv0)
          · rintro ⟨⟨hy₁, hy₂⟩, hne⟩
            have huv0 : u - v ≠ 0 := sub_ne_zero.2 huv
            let a : ZMod p := (y₁ - y₂) * (u - v)⁻¹
            let b : ZMod p := y₁ - a * u
            have ha0 : a ≠ 0 := mul_ne_zero (sub_ne_zero.2 hne) (inv_ne_zero huv0)
            have h1 : a * u + b = y₁ := by dsimp only [b]; ring
            have h2 : a * v + b = y₂ := by
              have hdiff : a * (u - v) = y₁ - y₂ := by
                dsimp only [a]; rw [mul_assoc, inv_mul_cancel₀ huv0, mul_one]
              calc a * v + b = (a * u + b) - a * (u - v) := by ring
                _ = y₁ - (y₁ - y₂) := by rw [h1, hdiff]
                _ = y₂ := by ring
            exact ⟨(a, b), ⟨ha0, h1.symm ▸ hy₁, h2.symm ▸ hy₂⟩, Prod.ext h1 h2⟩
        have hinj : Set.InjOn φ (Ω.filter fun ω => ω.1 * u + ω.2 ∈ T ∧ ω.1 * v + ω.2 ∈ T) := by
          intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
          have h1 : a₁ * u + b₁ = a₂ * u + b₂ := congrArg Prod.fst heq
          have h2 : a₁ * v + b₁ = a₂ * v + b₂ := congrArg Prod.snd heq
          have hdiff : (a₁ - a₂) * (u - v) = 0 := by
            calc (a₁ - a₂) * (u - v) = (a₁ * u + b₁) - (a₂ * u + b₂) -
                ((a₁ * v + b₁) - (a₂ * v + b₂)) := by ring
              _ = 0 := by rw [h1, h2]; ring
          have ha : a₁ = a₂ :=
            sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_right (sub_ne_zero.2 huv))
          subst ha
          exact Prod.ext rfl (add_left_cancel h1)
        rw [← Finset.card_image_of_injOn hinj, hbij]
        have hpart : #((T ×ˢ T).filter fun xy => xy.1 ≠ xy.2) +
            #((T ×ˢ T).filter fun xy => xy.1 = xy.2) = #(T ×ˢ T) := by
          simpa using Finset.card_filter_add_card_filter_not
            (s := T ×ˢ T) (p := fun xy : ZMod p × ZMod p => xy.1 ≠ xy.2)
        have hdiag_T : #((T ×ˢ T).filter fun xy => xy.1 = xy.2) = B := by
          have heq : (T ×ˢ T).filter (fun xy => xy.1 = xy.2) = T.image fun x => (x, x) := by
            ext ⟨x, y⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
            constructor
            · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl⟩
            · rintro ⟨z, hz, hpair⟩
              have hx : z = x := congrArg Prod.fst hpair
              have hy : z = y := congrArg Prod.snd hpair
              exact ⟨⟨hx ▸ hz, hy ▸ hz⟩, by rw [← hx, ← hy]⟩
          rw [heq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), hTc]
        have hprod : #(T ×ˢ T) = B * B := by rw [Finset.card_product, hTc]
        rw [hdiag_T, hprod] at hpart
        have hsub : B * (B - 1) = B * B - B := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        omega
      have hinner : ∀ u ∈ S,
          ∑ v ∈ S, #(Ω.filter fun ω => ω.1 * u + ω.2 ∈ T ∧ ω.1 * v + ω.2 ∈ T) =
            (p - 1) * B + (B - 1) * (B * (B - 1)) := by
        intro u hu
        rw [← Finset.add_sum_erase _ _ hu, hdiag u]
        congr 1
        have hcongr : ∑ v ∈ S.erase u,
            #(Ω.filter fun ω => ω.1 * u + ω.2 ∈ T ∧ ω.1 * v + ω.2 ∈ T) =
            ∑ _v ∈ S.erase u, B * (B - 1) :=
          Finset.sum_congr rfl fun v hv => hoff u v (Finset.ne_of_mem_erase hv).symm
        rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hu, hSc]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hSc]
      ring
    -- 3. Pure integer Chebyshev identity!
    let Ω₀ := Ω.filter fun ω => X ω = 0
    let M : ℤ := #Ω
    let μ : ℤ := ((p : ℤ) - 1) * (B : ℤ) ^ 2
    have hM_eq : M = (p : ℤ) * ((p : ℤ) - 1) := by
      dsimp only [M]; rw [hΩ_card]; push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; ring
    have h1z : ∑ ω ∈ Ω, (X ω : ℤ) = μ := by
      have : (∑ ω ∈ Ω, X ω : ℕ) = (p - 1) * B ^ 2 := h1
      have hcast : (∑ ω ∈ Ω, (X ω : ℤ)) = (((p - 1) * B ^ 2 : ℕ) : ℤ) := by exact_mod_cast this
      rw [hcast]; push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; rfl
    have h2z : ∑ ω ∈ Ω, (X ω : ℤ) ^ 2 =
        ((p : ℤ) - 1) * (B : ℤ) ^ 2 + (B : ℤ) ^ 2 * ((B : ℤ) - 1) ^ 2 := by
      have hcast : (∑ ω ∈ Ω, (X ω : ℤ) ^ 2) =
          (((p - 1) * B ^ 2 + B ^ 2 * (B - 1) ^ 2 : ℕ) : ℤ) := by
        exact_mod_cast h2
      rw [hcast]
      push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub hBpos]
      ring
    have hlow : (#Ω₀ : ℤ) * μ ^ 2 ≤ ∑ ω ∈ Ω, (M * (X ω : ℤ) - μ) ^ 2 := by
      have hsub : ∑ ω ∈ Ω₀, (M * (X ω : ℤ) - μ) ^ 2 ≤ ∑ ω ∈ Ω, (M * (X ω : ℤ) - μ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      have heq : ∑ ω ∈ Ω₀, (M * (X ω : ℤ) - μ) ^ 2 = (#Ω₀ : ℤ) * μ ^ 2 := by
        have hcongr : ∑ ω ∈ Ω₀, (M * (X ω : ℤ) - μ) ^ 2 = ∑ _ω ∈ Ω₀, μ ^ 2 :=
          Finset.sum_congr rfl fun ω hω => by
            have h0 : X ω = 0 := (Finset.mem_filter.1 hω).2
            simp [h0]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      linarith
    have hrhs : ∑ ω ∈ Ω, (M * (X ω : ℤ) - μ) ^ 2 =
        (p : ℤ) * ((p : ℤ) - 1) ^ 2 * (B : ℤ) ^ 2 * ((p : ℤ) - B) ^ 2 := by
      have hexp : ∑ ω ∈ Ω, (M * (X ω : ℤ) - μ) ^ 2 =
          M ^ 2 * (∑ ω ∈ Ω, (X ω : ℤ) ^ 2) - 2 * M * μ * (∑ ω ∈ Ω, (X ω : ℤ)) +
            M * μ ^ 2 := by
        have hterm : ∀ ω ∈ Ω, (M * (X ω : ℤ) - μ) ^ 2 =
            M ^ 2 * (X ω : ℤ) ^ 2 - 2 * M * μ * (X ω : ℤ) + μ ^ 2 := fun _ _ => by ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      rw [hexp, h1z, h2z, hM_eq]
      dsimp only [μ]
      ring
    have hcomb : ((p : ℤ) - 1) ^ 2 * (B : ℤ) ^ 2 * ((#Ω₀ : ℤ) * (B : ℤ) ^ 2) ≤
        ((p : ℤ) - 1) ^ 2 * (B : ℤ) ^ 2 * ((p : ℤ) * ((p : ℤ) - B) ^ 2) := by
      have h1' : (#Ω₀ : ℤ) * μ ^ 2 =
          ((p : ℤ) - 1) ^ 2 * (B : ℤ) ^ 2 * ((#Ω₀ : ℤ) * (B : ℤ) ^ 2) := by dsimp only [μ]; ring
      have h2' : (p : ℤ) * ((p : ℤ) - 1) ^ 2 * (B : ℤ) ^ 2 * ((p : ℤ) - B) ^ 2 =
          ((p : ℤ) - 1) ^ 2 * (B : ℤ) ^ 2 * ((p : ℤ) * ((p : ℤ) - B) ^ 2) := by ring
      linarith
    have hfac_pos : (0 : ℤ) < ((p : ℤ) - 1) ^ 2 * (B : ℤ) ^ 2 := by
      have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by omega
      have hBp : (0 : ℤ) < (B : ℤ) := by omega
      positivity
    exact le_of_mul_le_mul_left hcomb hfac_pos
  -- Union bound over all `i : Fin n`!
  let S (i : Fin n) : Finset (ZMod p) :=
    (Finset.range B).image fun r => ((i.val * B + r : ℕ) : ZMod p)
  have hS_card : ∀ i : Fin n, #(S i) = B := by
    intro i
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro r₁ hr₁ r₂ hr₂ heq
    have h1lt : i.val * B + r₁ < p := by
      have h1 : (i.val + 1) * B ≤ n * B := Nat.mul_le_mul_right B i.isLt
      have h2 : n * B ≤ p := Nat.mul_div_le p n
      have h3 : r₁ < B := Finset.mem_range.1 hr₁
      rw [Nat.succ_mul] at h1; omega
    have h2lt : i.val * B + r₂ < p := by
      have h1 : (i.val + 1) * B ≤ n * B := Nat.mul_le_mul_right B i.isLt
      have h2 : n * B ≤ p := Nat.mul_div_le p n
      have h3 : r₂ < B := Finset.mem_range.1 hr₂
      rw [Nat.succ_mul] at h1; omega
    have hval1 : ((i.val * B + r₁ : ℕ) : ZMod p).val = i.val * B + r₁ :=
      ZMod.val_natCast_of_lt h1lt
    have hval2 : ((i.val * B + r₂ : ℕ) : ZMod p).val = i.val * B + r₂ :=
      ZMod.val_natCast_of_lt h2lt
    have := congrArg ZMod.val heq
    rw [hval1, hval2] at this
    omega
  let T (i : Fin n) : Finset (ZMod p) := (I i).image toZ
  have hT_card : ∀ i : Fin n, #(T i) = B := fun i => by
    rw [Finset.card_image_of_injective _ htoZ_inj, hIcard i]
  let bad (i : Fin n) : Finset (ZMod p × ZMod p) :=
    Ω.filter fun ω => #(S i |>.filter fun u => ω.1 * u + ω.2 ∈ T i) = 0
  let badAll := (Finset.univ : Finset (Fin n)).biUnion bad
  have hbadAll_lt : #badAll < #Ω := by
    have hbi : (#badAll : ℤ) ≤ ∑ i : Fin n, (#(bad i) : ℤ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hmul_le : (#badAll : ℤ) * (B : ℤ) ^ 2 ≤ (n : ℤ) * ((p : ℤ) * ((p : ℤ) - B) ^ 2) := by
      calc (#badAll : ℤ) * (B : ℤ) ^ 2
          ≤ (∑ i : Fin n, (#(bad i) : ℤ)) * (B : ℤ) ^ 2 :=
            mul_le_mul_of_nonneg_right hbi (sq_nonneg _)
        _ = ∑ i : Fin n, (#(bad i) : ℤ) * (B : ℤ) ^ 2 := Finset.sum_mul _ _ _
        _ ≤ ∑ _i : Fin n, (p : ℤ) * ((p : ℤ) - B) ^ 2 :=
            Finset.sum_le_sum fun i _ => hcheb (S i) (T i) (hS_card i) (hT_card i)
        _ = (n : ℤ) * ((p : ℤ) * ((p : ℤ) - B) ^ 2) := by simp
    have hstrict : (n : ℤ) * ((p : ℤ) * ((p : ℤ) - B) ^ 2) < (#Ω : ℤ) * (B : ℤ) ^ 2 := by
      rw [hΩ_card]
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
      have hnp_z : (n : ℤ) * (p : ℤ) < (B : ℤ) ^ 2 := by exact_mod_cast hnp
      have hpB_le : (p : ℤ) - (B : ℤ) ≤ (p : ℤ) - 1 := by omega
      have hpB_nn : (0 : ℤ) ≤ (p : ℤ) - (B : ℤ) := by omega
      have hpB_lt : (p : ℤ) - (B : ℤ) < (p : ℤ) := by omega
      have hsq : ((p : ℤ) - B) ^ 2 ≤ ((p : ℤ) - 1) * (p : ℤ) := by nlinarith
      have h1 : (n : ℤ) * ((p : ℤ) * ((p : ℤ) - B) ^ 2) ≤
          (p : ℤ) * ((p : ℤ) - 1) * ((n : ℤ) * (p : ℤ)) := by
        calc (n : ℤ) * ((p : ℤ) * ((p : ℤ) - B) ^ 2)
            = ((n : ℤ) * (p : ℤ)) * ((p : ℤ) - B) ^ 2 := by ring
          _ ≤ ((n : ℤ) * (p : ℤ)) * (((p : ℤ) - 1) * (p : ℤ)) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (p : ℤ) * ((p : ℤ) - 1) * ((n : ℤ) * (p : ℤ)) := by ring
      have hpos : (0 : ℤ) < (p : ℤ) * ((p : ℤ) - 1) := by nlinarith
      have h2 : (p : ℤ) * ((p : ℤ) - 1) * ((n : ℤ) * (p : ℤ)) <
          (p : ℤ) * ((p : ℤ) - 1) * (B : ℤ) ^ 2 := mul_lt_mul_of_pos_left hnp_z hpos
      linarith
    have hlt_z : (#badAll : ℤ) < (#Ω : ℤ) :=
      lt_of_mul_lt_mul_right (lt_of_le_of_lt hmul_le hstrict) (sq_nonneg (B : ℤ))
    exact_mod_cast hlt_z
  have hdiff_ne : (Ω \ badAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Ω ⊆ badAll := Finset.sdiff_eq_empty_iff_subset.1 hemp
    exact absurd (Finset.card_le_card hsub) (not_le.2 hbadAll_lt)
  obtain ⟨⟨a, b⟩, hab⟩ := hdiff_ne
  have ha_nz : a ≠ 0 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hab).1).2
  have ha_pos : 1 ≤ a.val := Nat.pos_of_ne_zero fun h0 => ha_nz ((ZMod.val_eq_zero a).1 h0)
  have ha_lt : a.val < p := a.val_lt
  have hb_lt : b.val < p := b.val_lt
  let t : ℕ := (a.val - 1) * p + b.val
  have ht_lt : t < p * (p - 1) := by
    have h1 : (a.val - 1 + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
    rw [Nat.succ_mul] at h1
    have h2 : (p - 1) * p = p * (p - 1) := Nat.mul_comm _ _
    omega
  refine ⟨t, ht_lt, fun i => ?_⟩
  have hnotbad : (a, b) ∉ bad i := fun hb' =>
    (Finset.mem_sdiff.1 hab).2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hb'⟩)
  have hpos_card : 0 < #((S i).filter fun u => a * u + b ∈ T i) := by
    by_contra h0
    have heq0 : #((S i).filter fun u => a * u + b ∈ T i) = 0 := by omega
    exact hnotbad (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hab).1, heq0⟩)
  obtain ⟨u, hu⟩ := Finset.card_pos.1 hpos_card
  obtain ⟨huS, huT⟩ := Finset.mem_filter.1 hu
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 huS
  obtain ⟨y, hyI, hyEq⟩ := Finset.mem_image.1 huT
  refine ⟨r, Finset.mem_range.1 hr, ?_⟩
  have ht_div : t / p = a.val - 1 := by
    dsimp only [t]; rw [Nat.mul_comm, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hb_lt, Nat.add_zero]
  have ht_mod : t % p = b.val := by
    dsimp only [t]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb_lt]
  have haff : affinePerm p t (i.val * B + r) = y.val := by
    unfold affinePerm
    rw [ht_div, ht_mod, Nat.sub_add_cancel ha_pos]
    have hcast : ((a.val * (i.val * B + r) + b.val : ℕ) : ZMod p) = toZ y := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val a, ZMod.natCast_zmod_val b]
      exact hyEq.symm
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt y.isLt] at hval
    exact hval
  have hfin : (⟨affinePerm p t (i.val * B + r), Nat.mod_lt _ hp.pos⟩ : Fin p) = y :=
    Fin.ext haff
  rwa [hfin]

/-! #### Rename Variables in an OBDD -/

private def renameNodes (f : ℕ → ℕ) :
    {m : ℕ} → BranchingProgram.Nodes ℕ Bool m → BranchingProgram.Nodes ℕ Bool m
  | _, .empty => .empty
  | _, .node P (.sink b) => .node (renameNodes f P) (.sink b)
  | _, .node P (.branch w next) => .node (renameNodes f P) (.branch (f w) next)

private def renameOBDD (f : ℕ → ℕ) (D : BranchingProgram ℕ Bool) : BranchingProgram ℕ Bool where
  nodes := renameNodes f D.nodes
  start := D.start

private theorem nodeRank_renameNodes (π f : ℕ → ℕ) :
    ∀ {m : ℕ} (P : BranchingProgram.Nodes ℕ Bool m) (u : Fin m),
      nodeRank π (renameNodes f P) u = nodeRank (fun w => π (f w)) P u := by
  intro m P
  induction P with
  | empty => intro u; exact u.elim0
  | node P step ih =>
    intro u
    induction u using Fin.lastCases with
    | last => cases step <;> simp [renameNodes, nodeRank_eq]
    | cast v => cases step <;> simp [renameNodes, ih v]

private theorem isOBDD_renameOBDD {σ π f : ℕ → ℕ} {ρ : ℕ → Option Bool}
    (hmono : ∀ u v, ρ u = none → ρ v = none → σ u < σ v → π (f u) < π (f v))
    {D : BranchingProgram ℕ Bool} (hD : IsOBDD σ D) :
    IsOBDD π (renameOBDD f (restrictOBDD ρ D)) := by
  have hR : IsOBDD σ (restrictOBDD ρ D) := isOBDD_restrictOBDD ρ hD
  have hnone : ∀ {m : ℕ} (P : BranchingProgram.Nodes ℕ Bool m) (u : Fin m)
      {w : ℕ} {next : Bool → Fin u.val},
      nodesStep (restrictOBDDBuild ρ P) u = .branch w next → ρ w = none := by
    intro m P
    induction P with
    | empty => intro u; exact u.elim0
    | node P step ih =>
      intro u w next hs
      induction u using Fin.lastCases with
      | last =>
        cases step with
        | sink _ =>
          simp only [restrictOBDDBuild_node_sink, nodesStep_last] at hs
          cases hs
        | branch i nxt =>
          cases hρ : ρ i with
          | none =>
            simp only [restrictOBDDBuild_node_branch, hρ, nodesStep_last,
              BranchingProgram.Step.branch.injEq] at hs
            exact hs.1 ▸ hρ
          | some _ =>
            simp only [restrictOBDDBuild_node_branch, hρ, nodesStep_last] at hs
            cases hs
      | cast v =>
        cases step with
        | sink _ =>
          simp only [restrictOBDDBuild_node_sink, nodesStep_castSucc] at hs
          exact ih v hs
        | branch i nxt =>
          cases hρ : ρ i with
          | none =>
            simp only [restrictOBDDBuild_node_branch, hρ, nodesStep_castSucc] at hs
            exact ih v hs
          | some _ =>
            simp only [restrictOBDDBuild_node_branch, hρ, nodesStep_castSucc] at hs
            exact ih v hs
  suffices ∀ {m : ℕ} (P : BranchingProgram.Nodes ℕ Bool m),
      NodesOrdered σ (restrictOBDDBuild ρ P) →
      NodesOrdered π (renameNodes f (restrictOBDDBuild ρ P)) from
    this D.nodes hR
  intro m P
  induction P with
  | empty => intro _; trivial
  | node P step ih =>
    intro hP
    cases step with
    | sink b => exact ⟨ih hP.1, trivial⟩
    | branch w next =>
      cases hρ : ρ w with
      | some _ =>
        simp only [restrictOBDDBuild_node_branch, hρ, renameNodes]
        exact ⟨ih hP.1, trivial⟩
      | none =>
        simp only [restrictOBDDBuild_node_branch, hρ, renameNodes] at hP ⊢
        refine ⟨ih hP.1, fun b => ?_⟩
        rw [nodeRank_renameNodes]
        have hlt := hP.2 b
        cases hsu : nodesStep (restrictOBDDBuild ρ P) (restrictOBDDResolve ρ P (next b)) with
        | sink _ => simp [nodeRank_eq, hsu]
        | branch w' next' =>
          have hρ' : ρ w' = none := hnone P _ hsu
          simp only [nodeRank_eq, hsu, stepRank_branch, WithTop.coe_lt_coe] at hlt ⊢
          exact hmono w w' hρ hρ' hlt

private theorem eval_renameOBDD_restrict (f : ℕ → ℕ) (ρ : ℕ → Option Bool)
    (D : BranchingProgram ℕ Bool) (α : ℕ → Bool) :
    (renameOBDD f (restrictOBDD ρ D)).eval α =
      D.eval (fun w => (ρ w).getD (α (f w))) := by
  have heq : ∀ {m : ℕ} (P : BranchingProgram.Nodes ℕ Bool m) (u : Fin m),
      (renameNodes f P).eval α u = P.eval (fun w => α (f w)) u := by
    intro m P
    induction P with
    | empty => intro u; exact u.elim0
    | node P step ih =>
      intro u
      induction u using Fin.lastCases with
      | last => cases step <;> simp [renameNodes, ih]
      | cast v => cases step <;> simp [renameNodes, ih]
  change (renameNodes f (restrictOBDD ρ D).nodes).eval α (restrictOBDD ρ D).start = _
  rw [heq]
  exact eval_restrictOBDD ρ D (fun w => α (f w))

/-- **Theorem 21 (OBDD lower bound)**: For ANY target variable ordering `π` (injective on
`0 .. n - 1`) and ANY ordering `σ` (injective on `0 .. p - 1`), any `σ`-OBDD refutation of
`segerlindTransform n φ` restricts to a `π`-OBDD refutation of `φ` of no greater size. -/
theorem theorem21_segerlind_obdd {n : ℕ} (hn : 1 ≤ n)
    {φ : CNF ℕ} (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n)
    {π σ : ℕ → ℕ}
    (hπ : ∀ i j, i < n → j < n → π i = π j → i = j)
    (hσ : ∀ u v, u < segerlindPrime n → v < segerlindPrime n → σ u = σ v → u = v)
    {ds' : List (BranchingProgram ℕ Bool)}
    (href : IsOBDDRefutation σ (segerlindTransform n φ) ds') :
    ∃ ds : List (BranchingProgram ℕ Bool),
      IsOBDDRefutation π φ ds ∧ obddProofSize ds ≤ obddProofSize ds' := by
  classical
  let p := segerlindPrime n
  have hpspec := segerlindPrime_spec n
  have hmax : max n 1 = n := max_eq_left hn
  have hp_gt : 4 * n ^ 3 < p := by simpa [p, hmax] using hpspec.1
  have hp_le : p ≤ 8 * n ^ 3 := by simpa [p, hmax] using hpspec.2.1
  have hp_prime : Nat.Prime p := hpspec.2.2
  let B := p / n
  have hB_ge : 4 * n ^ 2 ≤ B := by
    have h1 : 4 * n ^ 2 * n ≤ p := by nlinarith
    exact (Nat.le_div_iff_mul_le hn).2 h1
  have hnp_lt : n * p < B ^ 2 := by nlinarith
  -- Rank of `i : Fin n` under `π` and rank of `u : Fin p` under `σ`.
  let rankPi (i : Fin n) : ℕ := #(Finset.univ.filter fun j : Fin n => π j.val < π i.val)
  have hrankPi_lt : ∀ i : Fin n, rankPi i < n := fun i => by
    have hss : (Finset.univ.filter fun j : Fin n => π j.val < π i.val) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => by
        have : i ∈ Finset.univ.filter (fun j : Fin n => π j.val < π i.val) := by
          rw [h]; exact Finset.mem_univ i
        simp at this⟩
    simpa using Finset.card_lt_card hss
  have hrankPi_mono : ∀ i j : Fin n, π i.val < π j.val → rankPi i < rankPi j := by
    intro i j hij
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_trans hk hij
    · intro heq
      have hi : i ∈ Finset.univ.filter (fun k : Fin n => π k.val < π j.val) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩
      rw [← heq] at hi; simp at hi
  let rankSigma (u : Fin p) : ℕ := #(Finset.univ.filter fun v : Fin p => σ v.val < σ u.val)
  have hrankSigma_lt : ∀ u : Fin p, rankSigma u < p := fun u => by
    have hss : (Finset.univ.filter fun v : Fin p => σ v.val < σ u.val) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => by
        have : u ∈ Finset.univ.filter (fun v : Fin p => σ v.val < σ u.val) := by
          rw [h]; exact Finset.mem_univ u
        simp at this⟩
    simpa using Finset.card_lt_card hss
  have hrankSigma_mono : ∀ u v : Fin p, σ u.val < σ v.val → rankSigma u < rankSigma v := by
    intro u v huv
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_trans hk huv
    · intro heq
      have hu : u ∈ Finset.univ.filter (fun k : Fin p => σ k.val < σ v.val) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, huv⟩
      rw [← heq] at hu; simp at hu
  have hrankSigma_inj : Function.Injective rankSigma := by
    intro u v heq
    by_contra hne
    have hσne : σ u.val ≠ σ v.val := fun h => hne (Fin.ext (hσ u.val v.val u.isLt v.isLt h))
    rcases lt_or_gt_of_ne hσne with hlt | hgt
    · have := hrankSigma_mono u v hlt; omega
    · have := hrankSigma_mono v u hgt; omega
  have hrankSigma_img : Finset.univ.image rankSigma = Finset.range p := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_range.2 (hrankSigma_lt u)
    · rw [Finset.card_image_of_injective _ hrankSigma_inj, Finset.card_univ, Fintype.card_fin,
        Finset.card_range]
  -- Define the `n` consecutive `σ`-rank intervals of size `B` in `Fin p`.
  let I (i : Fin n) : Finset (Fin p) :=
    Finset.univ.filter fun u : Fin p =>
      rankPi i * B ≤ rankSigma u ∧ rankSigma u < rankPi i * B + B
  have hI_card : ∀ i : Fin n, #(I i) = B := by
    intro i
    let J : Finset ℕ := (Finset.range B).image fun r => rankPi i * B + r
    have hJ_card : #J = B := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
    have hbij : (I i).image rankSigma = J := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, J,
        Finset.mem_range, I]
      constructor
      · rintro ⟨u, ⟨hlo, hhi⟩, rfl⟩
        exact ⟨rankSigma u - rankPi i * B, by omega, by omega⟩
      · rintro ⟨r, hr, rfl⟩
        have hklt : rankPi i * B + r < p := by
          have h1 : (rankPi i + 1) * B ≤ n * B := Nat.mul_le_mul_right B (hrankPi_lt i)
          have h2 : n * B ≤ p := Nat.mul_div_le p n
          rw [Nat.succ_mul] at h1; omega
        have hkmem : rankPi i * B + r ∈ Finset.univ.image rankSigma := by
          rw [hrankSigma_img]; exact Finset.mem_range.2 hklt
        obtain ⟨u, _, hu⟩ := Finset.mem_image.1 hkmem
        exact ⟨u, ⟨by omega, by omega⟩, hu⟩
    rw [← Finset.card_image_of_injective (I i) hrankSigma_inj, hbij, hJ_card]
  -- Apply the 2-independent affine permutation hitting lemma!
  obtain ⟨t₀, ht₀_lt, ht₀_hit⟩ := exists_affinePerm_hitting_all hn hp_prime hnp_lt I hI_card
  let rPick (i : Fin n) : ℕ := Classical.choose (ht₀_hit i)
  have hrPick_lt : ∀ i : Fin n, rPick i < B := fun i => (Classical.choose_spec (ht₀_hit i)).1
  let uPick (i : Fin n) : ℕ := affinePerm p t₀ (i.val * B + rPick i)
  have huPick_lt : ∀ i : Fin n, uPick i < p := fun i => Nat.mod_lt _ hp_prime.pos
  have huPick_mem : ∀ i : Fin n, (⟨uPick i, huPick_lt i⟩ : Fin p) ∈ I i :=
    fun i => (Classical.choose_spec (ht₀_hit i)).2
  -- Show `π i < π j → σ (uPick i) < σ (uPick j)` and `uPick` is injective!
  have huPick_order : ∀ i j : Fin n, π i.val < π j.val → σ (uPick i) < σ (uPick j) := by
    intro i j hij
    have hi := (Finset.mem_filter.1 (huPick_mem i)).2
    have hj := (Finset.mem_filter.1 (huPick_mem j)).2
    have hrlt : rankPi i + 1 ≤ rankPi j := hrankPi_mono i j hij
    have hmul : (rankPi i + 1) * B ≤ rankPi j * B := Nat.mul_le_mul_right B hrlt
    rw [Nat.succ_mul] at hmul
    have hrank_lt : rankSigma ⟨uPick i, huPick_lt i⟩ < rankSigma ⟨uPick j, huPick_lt j⟩ := by omega
    by_contra hge
    have hle : σ (uPick j) ≤ σ (uPick i) := by omega
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hueq : (⟨uPick j, huPick_lt j⟩ : Fin p) = ⟨uPick i, huPick_lt i⟩ :=
        Fin.ext (hσ _ _ (huPick_lt j) (huPick_lt i) heq)
      rw [hueq] at hrank_lt; omega
    · have := hrankSigma_mono ⟨uPick j, huPick_lt j⟩ ⟨uPick i, huPick_lt i⟩ hlt
      omega
  have huPick_inj : ∀ i j : Fin n, uPick i = uPick j → i = j := by
    intro i j hij
    by_contra hne
    have hπne : π i.val ≠ π j.val := fun h => hne (Fin.ext (hπ i.val j.val i.isLt j.isLt h))
    rcases lt_or_gt_of_ne hπne with hlt | hgt
    · have := huPick_order i j hlt; rw [hij] at this; omega
    · have := huPick_order j i hgt; rw [hij] at this; omega
  -- `affinePerm p t₀` is injective on `0 .. p - 1`!
  have haff_inj : ∀ x y, x < p → y < p → affinePerm p t₀ x = affinePerm p t₀ y → x = y := by
    intro x y hx hy heq
    have : Fact p.Prime := ⟨hp_prime⟩
    have ha_lt : t₀ / p + 1 < p := by
      have hdiv : t₀ / p < p - 1 :=
        (Nat.div_lt_iff_lt_mul hp_prime.pos).2 (by rw [Nat.mul_comm]; exact ht₀_lt)
      have hp2 : 2 ≤ p := hp_prime.two_le
      omega
    let aZ : ZMod p := ((t₀ / p + 1 : ℕ) : ZMod p)
    have ha_nz : aZ ≠ 0 := by
      intro h0
      have hval := ZMod.val_natCast_of_lt ha_lt
      change aZ.val = t₀ / p + 1 at hval
      rw [h0, ZMod.val_zero] at hval
      exact Nat.succ_ne_zero _ hval.symm
    have hmod : (((t₀ / p + 1) * x + t₀ % p : ℕ) : ZMod p) =
        (((t₀ / p + 1) * y + t₀ % p : ℕ) : ZMod p) := by
      rw [← ZMod.natCast_mod ((t₀ / p + 1) * x + t₀ % p),
        ← ZMod.natCast_mod ((t₀ / p + 1) * y + t₀ % p)]
      exact congrArg (fun z : ℕ => (z : ZMod p)) heq
    have hmod' : aZ * (x : ZMod p) + ((t₀ % p : ℕ) : ZMod p) =
        aZ * (y : ZMod p) + ((t₀ % p : ℕ) : ZMod p) := by
      simpa only [aZ, Nat.cast_add, Nat.cast_mul] using hmod
    have hmul : aZ * (x : ZMod p) = aZ * (y : ZMod p) := add_right_cancel hmod'
    have hxy : (x : ZMod p) = (y : ZMod p) := mul_left_cancel₀ ha_nz hmul
    have hval := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hval
  -- Define the restriction `ρ` and renaming `f`!
  let ρ : ℕ → Option Bool := fun w =>
    if ∃ i : Fin n, uPick i = w then none
    else if w = p + t₀ then some true
    else some false
  let f : ℕ → ℕ := fun w =>
    if h : ∃ i : Fin n, uPick i = w then (Classical.choose h).val else 0
  have hf_uPick : ∀ i : Fin n, f (uPick i) = i.val := by
    intro i
    have hex : ∃ j : Fin n, uPick j = uPick i := ⟨i, rfl⟩
    simp only [f, hex, ↓reduceDIte]
    exact congrArg Fin.val (huPick_inj _ i (Classical.choose_spec hex))
  have hmono : ∀ u v, ρ u = none → ρ v = none → σ u < σ v → π (f u) < π (f v) := by
    intro u v hu hv hσuv
    have hex_u : ∃ i : Fin n, uPick i = u := by
      by_contra h; dsimp only [ρ] at hu; split_ifs at hu
    have hex_v : ∃ j : Fin n, uPick j = v := by
      by_contra h; dsimp only [ρ] at hv; split_ifs at hv
    obtain ⟨i, rfl⟩ := hex_u
    obtain ⟨j, rfl⟩ := hex_v
    rw [hf_uPick i, hf_uPick j]
    by_contra hge
    have hle : π j.val ≤ π i.val := by omega
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hij : j = i := Fin.ext (hπ j.val i.val j.isLt i.isLt heq)
      subst hij; omega
    · have := huPick_order j i hlt; omega
  let g (α : ℕ → Bool) : ℕ → Bool := fun w => (ρ w).getD (α (f w))
  have hg_sel : ∀ α t, g α (p + t) = decide (t = t₀) := by
    intro α t
    have hno : ¬ ∃ i : Fin n, uPick i = p + t := fun ⟨i, hi⟩ => by
      have := huPick_lt i; omega
    dsimp only [g, ρ]
    by_cases ht : t = t₀
    · subst ht; simp [hno]
    · simp [hno, ht]
  have hg_uPick : ∀ α (i : Fin n), g α (uPick i) = α i.val := by
    intro α i
    have hex : ∃ j : Fin n, uPick j = uPick i := ⟨i, rfl⟩
    simp only [g, ρ, hex, ↓reduceIte, Option.getD_none, hf_uPick i]
  have hg_other : ∀ α (i : Fin n) (r : ℕ), r < B → r ≠ rPick i →
      g α (affinePerm p t₀ (i.val * B + r)) = false := by
    intro α i r hr hne
    have hlt_w : affinePerm p t₀ (i.val * B + r) < p := Nat.mod_lt _ hp_prime.pos
    have hno : ¬ ∃ j : Fin n, uPick j = affinePerm p t₀ (i.val * B + r) := by
      rintro ⟨j, hj⟩
      have h1lt : j.val * B + rPick j < p := by
        have h1 : (j.val + 1) * B ≤ n * B := Nat.mul_le_mul_right B j.isLt
        have h2 : n * B ≤ p := Nat.mul_div_le p n
        have h3 := hrPick_lt j; rw [Nat.succ_mul] at h1; omega
      have h2lt : i.val * B + r < p := by
        have h1 : (i.val + 1) * B ≤ n * B := Nat.mul_le_mul_right B i.isLt
        have h2 : n * B ≤ p := Nat.mul_div_le p n
        rw [Nat.succ_mul] at h1; omega
      have heq := haff_inj _ _ h1lt h2lt hj
      have hBpos : 0 < B := by nlinarith
      have hdiv1 : (j.val * B + rPick j) / B = j.val := by
        rw [Nat.mul_comm j.val B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt (hrPick_lt j),
          Nat.add_zero]
      have hdiv2 : (i.val * B + r) / B = i.val := by
        rw [Nat.mul_comm i.val B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hr, Nat.add_zero]
      have hij : j = i := Fin.ext (by rw [← hdiv1, ← hdiv2, heq])
      subst hij; omega
    have hne_sel : affinePerm p t₀ (i.val * B + r) ≠ p + t₀ := by omega
    simp [g, ρ, hno, hne_sel]
  -- Apply `obddRefutation_map_of_transform` to `F D := renameOBDD f (restrictOBDD ρ D)`!
  refine obddRefutation_map_of_transform (fun D => renameOBDD f (restrictOBDD ρ D)) g
    (fun D hD => isOBDD_renameOBDD hmono hD)
    (fun D => le_rfl)
    (fun D α => eval_renameOBDD_restrict f ρ D α)
    (fun c' hc' => ?_) href
  simp only [segerlindTransform, List.mem_cons] at hc'
  have hp_def : segerlindPrime n = p := rfl
  rcases hc' with rfl | hrest
  · -- Selector clause `⋁_{t < K} s_t` evaluates to `true` (at `t₀`).
    left; intro α
    rw [Clause.eval_eq_true_iff]
    refine ⟨(p + t₀, true), List.mem_map.2 ⟨t₀, List.mem_range.2 ht₀_lt, rfl⟩, ?_⟩
    simp [hg_sel α t₀]
  · obtain ⟨t, ht_mem, hrest₂⟩ := List.mem_flatMap.1 hrest
    obtain ⟨c, hc_mem, hc'_mem⟩ := List.mem_flatMap.1 hrest₂
    obtain ⟨fn, hfn_mem, rfl⟩ := List.mem_map.1 hc'_mem
    by_cases htt : t = t₀
    · subst t
      -- Check whether `fn` matches `rPick` on every negative literal of `c`.
      by_cases hmatch : ∀ l, (hl : l ∈ c) → l.2 = false → fn l.1 = rPick ⟨l.1, hvars c hc_mem l hl⟩
      · right
        refine ⟨c, hc_mem, fun α => ?_⟩
        apply Bool.eq_iff_iff.2
        simp only [segerlindClause, Clause.eval_eq_true_iff, List.mem_cons, List.mem_append,
          List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true']
        constructor
        · rintro ⟨lit, hlit, hev⟩
          rcases hlit with rfl | (⟨l, ⟨hlc, hlpos⟩, r, hr, rfl⟩ | ⟨l, ⟨hlc, hlneg⟩, rfl⟩)
          · change g α (p + t₀) = false at hev
            simp [hg_sel α t₀] at hev
          · have hlt_l : l.1 < n := hvars c hc_mem l hlc
            have hBeq : segerlindBlock n (segerlindPrime n) = B := by
              simp [segerlindBlock, hmax, B, p]
            rw [hBeq] at hr hev
            change g α (affinePerm p t₀ (l.1 * B + r)) = true at hev
            by_cases hrr : r = rPick ⟨l.1, hlt_l⟩
            · subst hrr
              refine ⟨l, hlc, ?_⟩
              cases l with
              | mk v b =>
                simp only at hlpos; subst hlpos
                have hu := hg_uPick α ⟨v, hlt_l⟩
                dsimp only [uPick] at hu
                simpa [hu] using hev
            · simp [hg_other α ⟨l.1, hlt_l⟩ r hr hrr] at hev
          · have hlt_l : l.1 < n := hvars c hc_mem l hlc
            have hBeq : segerlindBlock n (segerlindPrime n) = B := by
              simp [segerlindBlock, hmax, B, p]
            rw [hBeq] at hev
            have hfn_eq : fn l.1 = rPick ⟨l.1, hlt_l⟩ := hmatch l hlc hlneg
            rw [hfn_eq] at hev
            change g α (affinePerm p t₀ (l.1 * B + rPick ⟨l.1, hlt_l⟩)) = false at hev
            refine ⟨l, hlc, ?_⟩
            cases l with
            | mk v b =>
              simp only at hlneg; subst hlneg
              have hu := hg_uPick α ⟨v, hlt_l⟩
              dsimp only [uPick] at hu
              simpa [hu] using hev
        · rintro ⟨⟨v, b⟩, hlc, hev⟩
          have hvlt : v < n := hvars c hc_mem (v, b) hlc
          have hBeq_p : segerlindBlock n p = B := by simp [segerlindBlock, hmax, B]
          have hBeq : segerlindBlock n (segerlindPrime n) = B := hBeq_p
          cases b with
          | true =>
            refine ⟨(uPick ⟨v, hvlt⟩, true), Or.inr (Or.inl ⟨(v, true), ⟨hlc, rfl⟩,
              rPick ⟨v, hvlt⟩, hBeq.symm ▸ hrPick_lt ⟨v, hvlt⟩, ?_⟩), ?_⟩
            · simp [uPick, hp_def, hBeq_p]
            · simpa [hg_uPick] using hev
          | false =>
            have hfn_eq : fn v = rPick ⟨v, hvlt⟩ := hmatch (v, false) hlc rfl
            refine ⟨(uPick ⟨v, hvlt⟩, false), Or.inr (Or.inr ⟨(v, false), ⟨hlc, rfl⟩, ?_⟩), ?_⟩
            · simp [uPick, hfn_eq, hp_def, hBeq_p]
            · simpa [hg_uPick] using hev
      · -- Some negative literal has `fn l.1 ≠ rPick`, so `(affinePerm ..., false)` is `true`!
        left; intro α
        rw [Clause.eval_eq_true_iff]
        push Not at hmatch
        obtain ⟨l, hlc, hlneg, hne⟩ := hmatch
        have hlt_l : l.1 < n := hvars c hc_mem l hlc
        have hBeq_p : segerlindBlock n p = B := by simp [segerlindBlock, hmax, B]
        have hBeq : segerlindBlock n (segerlindPrime n) = B := hBeq_p
        have hfn_lt : fn l.1 < B := by
          have hmem_neg : l.1 ∈ ((c.filter fun l => !l.2).map Prod.fst).dedup :=
            List.mem_dedup.2 (List.mem_map.2 ⟨l, List.mem_filter.2 ⟨hlc, by simp [hlneg]⟩, rfl⟩)
          simpa [hBeq] using mem_enumNegMaps_lt (segerlindBlock n (segerlindPrime n)) _
            fn hfn_mem l.1 hmem_neg
        refine ⟨(affinePerm p t₀ (l.1 * B + fn l.1), false), ?_, ?_⟩
        · simp only [segerlindClause, hp_def, hBeq_p, List.mem_cons, List.mem_append, List.mem_map,
            List.mem_filter]
          exact Or.inr (Or.inr ⟨l, ⟨hlc, by simp [hlneg]⟩, rfl⟩)
        · simp [hg_other α ⟨l.1, hlt_l⟩ (fn l.1) hfn_lt hne]
    · -- `t ≠ t₀`: `(p + t, false)` evaluates to `true`!
      left; intro α
      rw [Clause.eval_eq_true_iff]
      exact ⟨(p + t, false), List.mem_cons_self, by simp [hg_sel α t, htt]⟩

/-! #### Theorem 21: Resolution Upper Bound `s · n^{O(w)}` -/

private theorem negVars_dedup_length_le (c : Clause ℕ) :
    ((c.filter fun l => !l.2).map Prod.fst).dedup.length ≤ clauseNegWidth c := by
  have hcard : ((c.filter fun l => !l.2).map Prod.fst).dedup.length =
      ((c.filter fun l => !l.2).map Prod.fst).dedup.toFinset.card :=
    (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm
  have himg : ((c.filter fun l => !l.2).map Prod.fst).dedup.toFinset =
      (c.filter fun l => !l.2).toFinset.image Prod.fst := by
    ext x; simp
  rw [hcard, himg]
  exact Finset.card_image_le

private theorem segerlindClause_congr {n p t : ℕ} {c : Clause ℕ} {f g : ℕ → ℕ}
    (h : ∀ l ∈ c, l.2 = false → f l.1 = g l.1) :
    segerlindClause n p t c f = segerlindClause n p t c g := by
  dsimp only [segerlindClause]
  congr 1; congr 1
  refine List.map_congr_left fun l hl => ?_
  have hlc := (List.mem_filter.1 hl).1
  have hlf : l.2 = false := by simpa using (List.mem_filter.1 hl).2
  rw [h l hlc hlf]

private theorem resolve_elim_all_pos {Φ : CNF ℕ} {ls₀ : List (Clause ℕ)} (hp₀ : Φ.IsProof ls₀)
    {vs : List ℕ} {C D : Clause ℕ} {c₀ : Clause ℕ}
    (hc₀_mem : c₀ ∈ ls₀)
    (hc₀_sub : ∀ l ∈ c₀, l ∈ vs.map (fun v => (v, true)) ∨ l ∈ C)
    (hneg : ∀ v ∈ vs, ∃ d ∈ ls₀, ∀ l ∈ d, l = (v, false) ∨ l ∈ D) :
    ∃ (ls₁ : List (Clause ℕ)) (c₁ : Clause ℕ),
      Φ.IsProof ls₁ ∧ (∀ e ∈ ls₀, e ∈ ls₁) ∧ ls₁.length ≤ ls₀.length + vs.length ∧
      c₁ ∈ ls₁ ∧ (∀ l ∈ c₁, l ∈ C ∨ l ∈ D) := by
  induction vs generalizing ls₀ c₀ C with
  | nil =>
    refine ⟨ls₀, c₀, hp₀, fun _ h => h, by simp, hc₀_mem, fun l hl => ?_⟩
    rcases hc₀_sub l hl with h1 | h2
    · exact (List.not_mem_nil h1).elim
    · exact Or.inl h2
  | cons v rest ih =>
    obtain ⟨d, hdm, hds⟩ := hneg v List.mem_cons_self
    by_cases hvp : (v, true) ∈ c₀
    · by_cases hvn : (v, false) ∈ d
      · let c' := c₀.resolvent d v
        let ls' := c' :: ls₀
        have hp' : Φ.IsProof ls' := .resolvent v hp₀ hc₀_mem hdm hvp hvn
        have hc'_sub : ∀ l ∈ c', l ∈ rest.map (fun u => (u, true)) ∨ l ∈ C ++ D := by
          intro l hl
          simp only [c', Clause.resolvent, List.mem_append, List.mem_filter,
            decide_eq_true_eq] at hl
          rcases hl with ⟨hl0, hne⟩ | ⟨hld, hne⟩
          · rcases hc₀_sub l hl0 with h1 | h2
            · rcases List.mem_cons.1 h1 with rfl | hr
              · exact (hne rfl).elim
              · exact Or.inl hr
            · exact Or.inr (List.mem_append_left _ h2)
          · rcases hds l hld with rfl | hdD
            · exact (hne rfl).elim
            · exact Or.inr (List.mem_append_right _ hdD)
        obtain ⟨ls₁, c₁, hp₁, hsub₁, hlen₁, hc₁m, hc₁s⟩ :=
          ih hp' List.mem_cons_self (C := C ++ D) hc'_sub
            (fun u hu => by
              obtain ⟨du, hdum, hdus⟩ := hneg u (List.mem_cons_of_mem _ hu)
              exact ⟨du, List.mem_cons_of_mem _ hdum, hdus⟩)
        refine ⟨ls₁, c₁, hp₁, fun e he => hsub₁ e (List.mem_cons_of_mem _ he),
          by simp [ls'] at hlen₁ ⊢; omega, hc₁m, fun l hl => ?_⟩
        rcases hc₁s l hl with hCD | hD
        · exact List.mem_append.1 hCD
        · exact Or.inr hD
      · exact ⟨ls₀, d, hp₀, fun _ h => h, Nat.le_add_right _ _, hdm, fun l hl =>
          Or.inr ((hds l hl).resolve_left (fun h => hvn (h ▸ hl)))⟩
    · have hc₀_rest : ∀ l ∈ c₀, l ∈ rest.map (fun u => (u, true)) ∨ l ∈ C := fun l hl => by
        rcases hc₀_sub l hl with h1 | h2
        · rcases List.mem_cons.1 h1 with rfl | hr
          · exact (hvp hl).elim
          · exact Or.inl hr
        · exact Or.inr h2
      obtain ⟨ls₁, c₁, hp₁, hsub₁, hlen₁, hc₁m, hc₁s⟩ :=
        ih hp₀ hc₀_mem hc₀_rest (fun u hu => hneg u (List.mem_cons_of_mem _ hu))
      exact ⟨ls₁, c₁, hp₁, hsub₁, by simp; omega, hc₁m, hc₁s⟩

/-- **Theorem 21 (Resolution upper bound)**: If `φ` has a resolution refutation of size `s` and
negative width `w`, then `segerlindTransform n φ` has a resolution refutation of size at most
`K * (s * (B + 1) * B ^ w + 1) + 1` where `p = segerlindPrime n ≤ 8 * n^3`, `K = p * (p - 1)`,
and `B = p / max n 1 ≤ 8 * n^2` — i.e., `s · n^{O(w)}`. -/
theorem theorem21_segerlind_resolution {n s w : ℕ} {φ : CNF ℕ}
    (href : RefutableInSizeAndNegWidth φ s w) :
    let p := segerlindPrime n
    let K := p * (p - 1)
    let B := segerlindBlock n p
    RefutableInSize (segerlindTransform n φ) (K * (s * (B + 1) * B ^ w + 1) + 1) := by
  let p := segerlindPrime n
  let K := p * (p - 1)
  let B := segerlindBlock n p
  let Ψ := segerlindTransform n φ
  have hpspec := segerlindPrime_spec n
  have hBpos : 1 ≤ B := by
    have h1 : 4 * (max n 1) ^ 3 < p := hpspec.1
    have hm1 : 1 ≤ max n 1 := le_max_right n 1
    have h2 : max n 1 ≤ p := by
      have hpow : max n 1 ≤ (max n 1) ^ 3 := le_self_pow₀ hm1 (by omega)
      omega
    exact (Nat.le_div_iff_mul_le hm1).2 (by omega)
  obtain ⟨ls, hp, hnil, hlen, hnw⟩ := href
  -- Step 1: For any fixed `t < K`, derive a subclause of `[(p + t, false)]` from `ls₀`
  -- in at most `s * (B + 1) * B ^ w` steps!
  have hderive_t : ∀ (t : ℕ), t < K → ∀ (ls₀ : List (Clause ℕ)), Ψ.IsProof ls₀ →
      ∃ (ls₁ : List (Clause ℕ)) (u : Clause ℕ),
        Ψ.IsProof ls₁ ∧ (∀ e ∈ ls₀, e ∈ ls₁) ∧
        ls₁.length ≤ ls₀.length + s * (B + 1) * B ^ w ∧
        u ∈ ls₁ ∧ (∀ l ∈ u, l = (p + t, false)) := by
    intro t ht ls₀ hp₀
    have hsim : ∀ (ms : List (Clause ℕ)), φ.IsProof ms →
        (∀ c ∈ ms, clauseNegWidth c ≤ w) →
        ∃ ls₁ : List (Clause ℕ),
          Ψ.IsProof ls₁ ∧ (∀ e ∈ ls₀, e ∈ ls₁) ∧
          ls₁.length ≤ ls₀.length + ms.length * ((B + 1) * B ^ w) ∧
          ∀ c ∈ ms, ∀ f : ℕ → ℕ, (∀ v, f v < B) →
            ∃ d ∈ ls₁, ∀ l ∈ d, l ∈ segerlindClause n p t c f := by
      intro ms hpm
      induction hpm with
      | nil =>
        intro _
        exact ⟨ls₀, hp₀, fun _ h => h, by simp, fun _ h => (List.not_mem_nil h).elim⟩
      | @mem rest c _ hc ih =>
        intro hnw'
        obtain ⟨ls₁, hp₁, hsub₁, hlen₁, hcov₁⟩ := ih fun e he => hnw' e (List.mem_cons_of_mem _ he)
        have hadd : ∀ (axs : List (Clause ℕ)), (∀ a ∈ axs, a ∈ Ψ) →
            ∀ lsA, Ψ.IsProof lsA →
            ∃ lsB, Ψ.IsProof lsB ∧ (∀ e ∈ lsA, e ∈ lsB) ∧ (∀ a ∈ axs, a ∈ lsB) ∧
              lsB.length ≤ lsA.length + axs.length := by
          intro axs
          induction axs with
          | nil =>
            intro _ lsA hpA
            exact ⟨lsA, hpA, fun _ h => h, fun _ h => (List.not_mem_nil h).elim, by simp⟩
          | cons a rest' iha =>
            intro hax lsA hpA
            obtain ⟨lsB, hpB, hsA, hr, hlB⟩ :=
              iha (fun x hx => hax x (List.mem_cons_of_mem _ hx)) lsA hpA
            refine ⟨a :: lsB, .mem hpB (hax a List.mem_cons_self),
              fun e he => List.mem_cons_of_mem _ (hsA e he),
              fun x hx => by
                rcases List.mem_cons.1 hx with rfl | hxr
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (hr x hxr),
              by simp; omega⟩
        have hax_mem : ∀ a ∈ segerlindLiftClause n p t c, a ∈ Ψ := fun a ha =>
          List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht,
            List.mem_flatMap.2 ⟨c, hc, ha⟩⟩)
        obtain ⟨ls₂, hp₂, hsub₂, hax₂, hlen₂⟩ := hadd _ hax_mem ls₁ hp₁
        have hneg_len : ((c.filter fun l => !l.2).map Prod.fst).dedup.length ≤ w :=
          (negVars_dedup_length_le c).trans (hnw' c List.mem_cons_self)
        have hlc_len : (segerlindLiftClause n p t c).length ≤ (B + 1) * B ^ w := by
          unfold segerlindLiftClause
          rw [List.length_map, length_enumNegMaps]
          have hpow : B ^ ((c.filter fun l => !l.2).map Prod.fst).dedup.length ≤ B ^ w :=
            Nat.pow_le_pow_right hBpos hneg_len
          calc B ^ ((c.filter fun l => !l.2).map Prod.fst).dedup.length
              ≤ 1 * B ^ w := by simpa using hpow
            _ ≤ (B + 1) * B ^ w := Nat.mul_le_mul_right _ (by omega)
        refine ⟨ls₂, hp₂, fun e he => hsub₂ e (hsub₁ e he), ?_, fun e he f hf => ?_⟩
        · rw [List.length_cons, Nat.succ_mul]; omega
        · rcases List.mem_cons.1 he with rfl | hem
          · obtain ⟨g, hgm, hge⟩ := exists_mem_enumNegMaps_agree B
              ((e.filter fun l => !l.2).map Prod.fst).dedup (List.nodup_dedup _) f
              (fun v _ => hf v)
            have hcongr : segerlindClause n p t e g = segerlindClause n p t e f :=
              segerlindClause_congr fun l hle hlf =>
                hge l.1 (List.mem_dedup.2 (List.mem_map.2
                  ⟨l, List.mem_filter.2 ⟨hle, by simp [hlf]⟩, rfl⟩))
            exact ⟨segerlindClause n p t e g,
              hax₂ _ (List.mem_map.2 ⟨g, hgm, rfl⟩), by rw [hcongr]; exact fun _ h => h⟩
          · obtain ⟨d, hdm, hds⟩ := hcov₁ e hem f hf
            exact ⟨d, hsub₂ d hdm, hds⟩
      | @resolvent rest c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
        intro hnw'
        obtain ⟨ls₁, hp₁, hsub₁, hlen₁, hcov₁⟩ := ih fun e he => hnw' e (List.mem_cons_of_mem _ he)
        set r := c₁.resolvent c₂ v
        set negVars := ((r.filter fun l => !l.2).map Prod.fst).dedup
        have hneg_len : negVars.length ≤ w :=
          (negVars_dedup_length_le r).trans (hnw' r List.mem_cons_self)
        -- For a single map `f`, derive a subclause of `segerlindClause n p t r f` in `≤ B` steps!
        have hderive_one : ∀ (f : ℕ → ℕ), (∀ u, f u < B) →
            ∀ lsA, Ψ.IsProof lsA → (∀ e ∈ ls₁, e ∈ lsA) →
            ∃ (lsB : List (Clause ℕ)) (cr : Clause ℕ),
              Ψ.IsProof lsB ∧ (∀ e ∈ lsA, e ∈ lsB) ∧ lsB.length ≤ lsA.length + B ∧
              cr ∈ lsB ∧ (∀ l ∈ cr, l ∈ segerlindClause n p t r f) := by
          intro f hf lsA hpA hsubA
          obtain ⟨d₁, hd₁m, hd₁s⟩ := hcov₁ c₁ h₁ f hf
          let vs : List ℕ := (List.range B).map fun k => affinePerm p t (v * B + k)
          have hvs_len : vs.length = B := by simp [vs]
          have hd₁_split : ∀ l ∈ d₁,
              l ∈ vs.map (fun u => (u, true)) ∨ l ∈ segerlindClause n p t r f := by
            intro l hl
            have hmem := hd₁s l hl
            simp only [segerlindClause, List.mem_cons, List.mem_append, List.mem_flatMap,
              List.mem_map, List.mem_filter, List.mem_range] at hmem
            rcases hmem with rfl | (⟨l₀, ⟨hl₀, hl₀p⟩, k, hk, rfl⟩ | ⟨l₀, ⟨hl₀, hl₀n⟩, rfl⟩)
            · exact Or.inr List.mem_cons_self
            · by_cases hlv : l₀.1 = v
              · left
                exact List.mem_map.2 ⟨affinePerm p t (v * B + k),
                  List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩, by rw [hlv]⟩
              · right
                have hl₀r : l₀ ∈ r := List.mem_append_left _ (List.mem_filter.2 ⟨hl₀, by
                  simp only [decide_eq_true_eq, ne_eq]
                  intro heq; exact hlv (congrArg Prod.fst heq)⟩)
                refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.2
                  ⟨l₀, List.mem_filter.2 ⟨hl₀r, hl₀p⟩,
                    List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩))
            · right
              have hl₀r : l₀ ∈ r := List.mem_append_left _ (List.mem_filter.2 ⟨hl₀, by
                simp only [decide_eq_true_eq, ne_eq]; intro heq
                have : l₀.2 = true := congrArg Prod.snd heq
                simp [this] at hl₀n⟩)
              exact List.mem_cons_of_mem _ (List.mem_append_right _
                (List.mem_map.2 ⟨l₀, List.mem_filter.2 ⟨hl₀r, hl₀n⟩, rfl⟩))
          have hneg_vs : ∀ u ∈ vs, ∃ d ∈ lsA,
              ∀ l ∈ d, l = (u, false) ∨ l ∈ segerlindClause n p t r f := by
            intro u hu
            obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hu
            have hklt : k < B := List.mem_range.1 hk
            let fk := Function.update f v k
            have hfk : ∀ z, fk z < B := fun z => by
              by_cases hz : z = v
              · subst hz; simp [fk, hklt]
              · simp [fk, hz, hf z]
            obtain ⟨d₂, hd₂m, hd₂s⟩ := hcov₁ c₂ h₂ fk hfk
            refine ⟨d₂, hsubA d₂ hd₂m, fun l hl => ?_⟩
            have hmem := hd₂s l hl
            simp only [segerlindClause, List.mem_cons, List.mem_append, List.mem_flatMap,
              List.mem_map, List.mem_filter, List.mem_range] at hmem
            rcases hmem with rfl | (⟨l₀, ⟨hl₀, hl₀p⟩, j, hj, rfl⟩ | ⟨l₀, ⟨hl₀, hl₀n⟩, rfl⟩)
            · exact Or.inr List.mem_cons_self
            · right
              have hl₀r : l₀ ∈ r := List.mem_append_right _ (List.mem_filter.2 ⟨hl₀, by
                simp only [decide_eq_true_eq, ne_eq]; intro heq
                have : l₀.2 = false := congrArg Prod.snd heq
                simp [this] at hl₀p⟩)
              exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.2
                ⟨l₀, List.mem_filter.2 ⟨hl₀r, hl₀p⟩,
                  List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩))
            · by_cases hlv : l₀.1 = v
              · left; rw [hlv]; simp [fk, B]
              · right
                have hl₀r : l₀ ∈ r := List.mem_append_right _ (List.mem_filter.2 ⟨hl₀, by
                  simp only [decide_eq_true_eq, ne_eq]
                  intro heq; exact hlv (congrArg Prod.fst heq)⟩)
                have hfk_eq : fk l₀.1 = f l₀.1 := Function.update_of_ne hlv _ _
                rw [hfk_eq]
                exact List.mem_cons_of_mem _ (List.mem_append_right _
                  (List.mem_map.2 ⟨l₀, List.mem_filter.2 ⟨hl₀r, hl₀n⟩, rfl⟩))
          obtain ⟨lsB, cr, hpB, hsubB, hlenB, hcrm, hcrs⟩ :=
            resolve_elim_all_pos hpA (hsubA d₁ hd₁m) hd₁_split hneg_vs
          refine ⟨lsB, cr, hpB, hsubB, hvs_len ▸ hlenB, hcrm, fun l hl => ?_⟩
          rcases hcrs l hl with h | h <;> exact h
        -- Iterate `hderive_one` over all `g ∈ enumNegMaps B negVars`!
        have hloop : ∀ (gs : List (ℕ → ℕ)), (∀ g ∈ gs, ∀ u, g u < B) →
            ∃ ls₂, Ψ.IsProof ls₂ ∧ (∀ e ∈ ls₁, e ∈ ls₂) ∧
              ls₂.length ≤ ls₁.length + gs.length * B ∧
              ∀ g ∈ gs, ∃ cr ∈ ls₂, ∀ l ∈ cr, l ∈ segerlindClause n p t r g := by
          intro gs
          induction gs with
          | nil =>
            intro _
            exact ⟨ls₁, hp₁, fun _ h => h, by simp, fun _ h => (List.not_mem_nil h).elim⟩
          | cons g rest' ihg =>
            intro hgs
            obtain ⟨lsA, hpA, hsubA, hlenA, hdoneA⟩ :=
              ihg fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
            obtain ⟨lsB, cr, hpB, hsubB, hlenB, hcrm, hcrs⟩ :=
              hderive_one g (hgs g List.mem_cons_self) lsA hpA hsubA
            refine ⟨lsB, hpB, fun e he => hsubB e (hsubA e he),
              by simp only [List.length_cons, Nat.succ_mul]; omega, fun g' hg' => ?_⟩
            rcases List.mem_cons.1 hg' with rfl | hgr
            · exact ⟨cr, hcrm, hcrs⟩
            · obtain ⟨c', hc'm, hc's⟩ := hdoneA g' hgr
              exact ⟨c', hsubB c' hc'm, hc's⟩
        have hgs_lt : ∀ g ∈ enumNegMaps B negVars, ∀ u, g u < B := by
          intro g hg u
          by_cases hu : u ∈ negVars
          · exact mem_enumNegMaps_lt B negVars g hg u hu
          · have hzero : ∀ (bs : List ℕ) (g : ℕ → ℕ),
                g ∈ enumNegMaps B bs → ∀ u, u ∉ bs → g u = 0 := by
              intro bs
              induction bs with
              | nil =>
                intro g hg u _; simp only [enumNegMaps, List.mem_singleton] at hg; subst hg; rfl
              | cons z rst ihz =>
                intro g hg u hu'
                obtain ⟨k, _, hg'⟩ := List.mem_flatMap.1 hg
                obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg'
                have hne : u ≠ z := fun h => hu' (h ▸ List.mem_cons_self)
                rw [Function.update_of_ne hne]
                exact ihz g₀ hg₀ u (fun h => hu' (List.mem_cons_of_mem _ h))
            rw [hzero negVars g hg u hu]; omega
        obtain ⟨ls₂, hp₂, hsub₂, hlen₂, hdone₂⟩ := hloop (enumNegMaps B negVars) hgs_lt
        refine ⟨ls₂, hp₂, fun e he => hsub₂ e (hsub₁ e he), ?_, fun e he f hf => ?_⟩
        · have hlen_maps : (enumNegMaps B negVars).length * B ≤ (B + 1) * B ^ w := by
            rw [length_enumNegMaps]
            have hpow : B ^ negVars.length ≤ B ^ w := Nat.pow_le_pow_right hBpos hneg_len
            calc B ^ negVars.length * B ≤ B ^ w * B := Nat.mul_le_mul_right B hpow
              _ = B * B ^ w := Nat.mul_comm _ _
              _ ≤ (B + 1) * B ^ w := Nat.mul_le_mul_right _ (by omega)
          rw [List.length_cons, Nat.succ_mul]; omega
        · rcases List.mem_cons.1 he with rfl | hem
          · obtain ⟨g, hgm, hge⟩ :=
              exists_mem_enumNegMaps_agree B negVars (List.nodup_dedup _) f (fun u _ => hf u)
            obtain ⟨cr, hcrm, hcrs⟩ := hdone₂ g hgm
            have hcongr : segerlindClause n p t r g = segerlindClause n p t r f :=
              segerlindClause_congr fun l hlr hlf =>
                hge l.1 (List.mem_dedup.2 (List.mem_map.2
                  ⟨l, List.mem_filter.2 ⟨hlr, by simp [hlf]⟩, rfl⟩))
            exact ⟨cr, hcrm, by rwa [← hcongr]⟩
          · obtain ⟨d, hdm, hds⟩ := hcov₁ e hem f hf
            exact ⟨d, hsub₂ d hdm, hds⟩
    obtain ⟨ls₁, hp₁, hsub₁, hlen₁, hcov₁⟩ := hsim ls hp hnw
    obtain ⟨u, hum, hus⟩ := hcov₁ [] hnil (fun _ => 0) (fun _ => by omega)
    have hu_sub : ∀ l ∈ u, l = (p + t, false) := fun l hl => by
      have := hus l hl
      simpa [segerlindClause] using this
    have hmul_le : ls.length * ((B + 1) * B ^ w) ≤ s * (B + 1) * B ^ w := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hlen
    exact ⟨ls₁, u, hp₁, hsub₁, by omega, hum, hu_sub⟩
  -- Step 2: Derive `[(p + t, false)]` for all `t < K` in `K * (s * (B + 1) * B ^ w)` steps!
  have hall_t : ∀ m ≤ K,
      ∃ lsM : List (Clause ℕ),
        Ψ.IsProof lsM ∧ lsM.length ≤ m * (s * (B + 1) * B ^ w) ∧
        ∀ t < m, ∃ u ∈ lsM, ∀ l ∈ u, l = (p + t, false) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨[], .nil, by simp, fun _ h => by omega⟩
    | succ m ihm =>
      intro hm
      obtain ⟨lsA, hpA, hlenA, hdoneA⟩ := ihm (Nat.le_of_succ_le hm)
      obtain ⟨lsB, u, hpB, hsubB, hlenB, hum, hus⟩ := hderive_t m hm lsA hpA
      refine ⟨lsB, hpB, by simp only [Nat.succ_mul]; omega, fun t ht => ?_⟩
      by_cases htm : t < m
      · obtain ⟨u', hu'm, hu's⟩ := hdoneA t htm
        exact ⟨u', hsubB u' hu'm, hu's⟩
      · have hteq : t = m := by omega
        subst hteq; exact ⟨u, hum, hus⟩
  obtain ⟨lsK, hpK, hlenK, hdoneK⟩ := hall_t K le_rfl
  -- Step 3: Resolve the selector clause `⋁_{t < K} s_t` against all `[(p + t, false)]`!
  let selClause : Clause ℕ := (List.range K).map fun t => (p + t, true)
  have hsel_mem : selClause ∈ Ψ := List.mem_cons_self
  let lsS := selClause :: lsK
  have hpS : Ψ.IsProof lsS := .mem hpK hsel_mem
  let vs : List ℕ := (List.range K).map fun t => p + t
  have hvs_len : vs.length = K := by simp [vs]
  have hsel_sub : ∀ l ∈ selClause, l ∈ vs.map (fun v => (v, true)) ∨ l ∈ ([] : Clause ℕ) := by
    intro l hl
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hl
    exact Or.inl (List.mem_map.2 ⟨p + t, List.mem_map.2 ⟨t, ht, rfl⟩, rfl⟩)
  have hneg_sel : ∀ v ∈ vs, ∃ d ∈ lsS, ∀ l ∈ d, l = (v, false) ∨ l ∈ ([] : Clause ℕ) := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hv
    obtain ⟨u, hum, hus⟩ := hdoneK t (List.mem_range.1 ht)
    exact ⟨u, List.mem_cons_of_mem _ hum, fun l hl => Or.inl (hus l hl)⟩
  obtain ⟨lsFin, cFin, hpFin, _, hlenFin, hcFin_m, hcFin_s⟩ :=
    resolve_elim_all_pos hpS List.mem_cons_self hsel_sub hneg_sel
  have hcFin_nil : cFin = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
    rcases hcFin_s l hl with h | h <;> exact List.not_mem_nil h
  refine ⟨lsFin, hpFin, hcFin_nil ▸ hcFin_m, ?_⟩
  have hbound : lsS.length + vs.length ≤ K * (s * (B + 1) * B ^ w + 1) + 1 := by
    simp only [lsS, List.length_cons, hvs_len]
    have hmul : K * (s * (B + 1) * B ^ w + 1) = K * (s * (B + 1) * B ^ w) + K := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  exact hlenFin.trans hbound

end SegerlindTransform

/-! ### Part 2: Corollary 23 (Composing Lemma 22 and Theorem 21) -/

section Corollary23

/-- **Corollary 23 transformation `𝒯`**: composes dual-rail encoding (`dualRail N`) with
Segerlind's order-oblivious transformation (`segerlindTransform (2 * N)`). -/
@[expose] def allOrdersTransform (N : ℕ) (φ : CNF ℕ) : CNF ℕ :=
  segerlindTransform (2 * N) (dualRail N φ)

/-- **Corollary 23 (OBDD lower bound)**: For ANY variable order `π` (injective on `ℕ`) and ANY
order `σ` (injective on `0 .. segerlindPrime (2 * N) - 1`), any `σ`-OBDD refutation of
`allOrdersTransform N φ` restricts to a `π`-OBDD refutation of `φ` of no greater size. -/
theorem corollary23_obdd {N : ℕ} (hN : 1 ≤ N) {φ : CNF ℕ}
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < N)
    {π σ : ℕ → ℕ} (hπ : Function.Injective π)
    (hσ : ∀ u v, u < segerlindPrime (2 * N) → v < segerlindPrime (2 * N) → σ u = σ v → u = v)
    {ds' : List (BranchingProgram ℕ Bool)}
    (href : IsOBDDRefutation σ (allOrdersTransform N φ) ds') :
    ∃ ds : List (BranchingProgram ℕ Bool),
      IsOBDDRefutation π φ ds ∧ obddProofSize ds ≤ obddProofSize ds' := by
  have hdual_vars : ∀ c ∈ dualRail N φ, ∀ l ∈ c, l.1 < 2 * N := dualRail_vars_lt hvars
  have hdual_inj : ∀ i j, i < 2 * N → j < 2 * N → dualRank π i = dualRank π j → i = j := by
    intro i j _ _ heq
    rw [dualRank_eq, dualRank_eq] at heq
    have hmod : i % 2 = j % 2 := by omega
    have hpi : π (i / 2) = π (j / 2) := by omega
    have hdiv : i / 2 = j / 2 := hπ hpi
    omega
  obtain ⟨ds₁, href₁, hsz₁⟩ :=
    theorem21_segerlind_obdd (by omega : 1 ≤ 2 * N) hdual_vars hdual_inj hσ href
  obtain ⟨ds₂, href₂, hsz₂⟩ := lemma22_dualRail_obdd hπ href₁
  exact ⟨ds₂, href₂, hsz₂.trans hsz₁⟩

/-- **Corollary 23 (Resolution upper bound)**: If `φ` (on variables `< N`, `N ≥ 1`) has a
resolution refutation of size `s`, then `allOrdersTransform N φ` has a resolution refutation of
size at most `s · O(N^12)` (explicitly `≤ 2 ^ 30 * N ^ 12 * (s + 1)`). -/
theorem corollary23_resolution {N s : ℕ} (hN : 1 ≤ N) {φ : CNF ℕ}
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < N)
    (href : RefutableInSize φ s) :
    RefutableInSize (allOrdersTransform N φ) (2 ^ 30 * N ^ 12 * (s + 1)) := by
  have hdual := lemma22_dualRail_resolution hvars href
  have hseg := theorem21_segerlind_resolution (n := 2 * N) hdual
  obtain ⟨ls, hp, hnil, hlen⟩ := hseg
  refine ⟨ls, hp, hnil, hlen.trans ?_⟩
  let p := segerlindPrime (2 * N)
  let K := p * (p - 1)
  let B := segerlindBlock (2 * N) p
  have hmax : max (2 * N) 1 = 2 * N := max_eq_left (by omega)
  have hpspec := segerlindPrime_spec (2 * N)
  have hp_le : p ≤ 64 * N ^ 3 := by
    have h1 : p ≤ 8 * (2 * N) ^ 3 := by simpa [p, hmax] using hpspec.2.1
    have h2 : 8 * (2 * N) ^ 3 = 64 * N ^ 3 := by ring
    omega
  have hK_le : K ≤ 4096 * N ^ 6 := by
    calc K = p * (p - 1) := rfl
      _ ≤ p * p := Nat.mul_le_mul_left p (Nat.sub_le p 1)
      _ ≤ (64 * N ^ 3) * (64 * N ^ 3) := Nat.mul_le_mul hp_le hp_le
      _ = 4096 * N ^ 6 := by ring
  have hB_le : B ≤ 32 * N ^ 2 := by
    change p / max (2 * N) 1 ≤ 32 * N ^ 2
    rw [hmax]
    exact Nat.div_le_of_le_mul (by
      have : 2 * N * (32 * N ^ 2) = 64 * N ^ 3 := by ring
      omega)
  have hB1_le : B + 1 ≤ 33 * N ^ 2 := by
    have : 1 ≤ N ^ 2 := Nat.pow_pos hN
    omega
  have hB2_le : B ^ 2 ≤ 1024 * N ^ 4 := by
    calc B ^ 2 = B * B := sq B
      _ ≤ (32 * N ^ 2) * (32 * N ^ 2) := Nat.mul_le_mul hB_le hB_le
      _ = 1024 * N ^ 4 := by ring
  have hB3_le : (B + 1) * B ^ 2 ≤ 33792 * N ^ 6 := by
    calc (B + 1) * B ^ 2 ≤ (33 * N ^ 2) * (1024 * N ^ 4) := Nat.mul_le_mul hB1_le hB2_le
      _ = 33792 * N ^ 6 := by ring
  have hN12 : 1 ≤ N ^ 12 := Nat.pow_pos hN
  have hN6 : 1 ≤ N ^ 6 := Nat.pow_pos hN
  have hinner : 3 * s * (B + 1) * B ^ 2 + 1 ≤ 101377 * N ^ 6 * (s + 1) := by
    calc 3 * s * (B + 1) * B ^ 2 + 1
        = 3 * s * ((B + 1) * B ^ 2) + 1 := by ring
      _ ≤ 3 * s * (33792 * N ^ 6) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hB3_le) 1
      _ ≤ 101376 * N ^ 6 * s + N ^ 6 := by nlinarith
      _ ≤ 101377 * N ^ 6 * (s + 1) := by nlinarith
  calc K * (3 * s * (B + 1) * B ^ 2 + 1) + 1
      ≤ (4096 * N ^ 6) * (101377 * N ^ 6 * (s + 1)) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul hK_le hinner) 1
    _ = 415240192 * N ^ 12 * (s + 1) + 1 := by ring
    _ ≤ 2 ^ 30 * N ^ 12 * (s + 1) := by nlinarith

end Corollary23

end Papers.lipics_mfcs_2022_59

end
