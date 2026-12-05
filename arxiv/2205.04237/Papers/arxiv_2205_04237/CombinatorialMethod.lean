module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mortaza Bayat, Hossein Teimoori Faal, "A
   Generalization of Tepper's Identity", arXiv:2205.04237 (v1),
   https://arxiv.org/abs/2205.04237. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Probability.UniformOn
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Combinatorial Method for Occupancy Counts and Alternating Binomial Power Sums

This module formalizes Section 2 of Mortaza Bayat and Hossein Teimoori Faal,
*A Generalization of Tepper's Identity* (`arXiv:2205.04237v1`).

## Main declarations

- `Papers.arxiv_2205_04237.emptyWagonSet`: assignments of `p` passengers to `r` wagons leaving
  a given wagon empty.
- `Papers.arxiv_2205_04237.exactImageFinset`: assignments of `p` passengers to `n` wagons
  occupying exactly `r` wagons.
- `Papers.arxiv_2205_04237.card_biUnion_emptyWagonSet`: inclusion-exclusion formula for the
  number of non-surjective assignments `Fin p → Fin r`.
- `Papers.arxiv_2205_04237.card_surjective_fin_eq`: alternating binomial formula for the number
  of surjective assignments `Fin p → Fin r`.
- `Papers.arxiv_2205_04237.card_exactImageFinset_eq` and
  `Papers.arxiv_2205_04237.card_exactImageFinset_eq_of_pos`: solution to Problem (a),
  counting assignments of `p` passengers to `n` wagons occupying exactly `r` wagons.
- `Papers.arxiv_2205_04237.uniformOn_exactImageFinset`: probability that `p` uniformly random
  particles hit exactly `r` of `n` receivers.
- `Papers.arxiv_2205_04237.alternating_choose_mul_pow_eq_zero`: vanishing of the alternating
  power-binomial sum for `1 ≤ p < n`.
- `Papers.arxiv_2205_04237.alternating_choose_mul_pow_self`: evaluation of the alternating
  power-binomial sum for `1 ≤ p = n`.

## Source correspondence

- Problem (a) & Solution (a) (`main.tex`, lines 137–220,
  Eq. (3)): `emptyWagonSet`, `exactImageFinset`, `card_biUnion_emptyWagonSet`,
  `card_surjective_fin_eq`, `card_exactImageFinset_eq`, `card_exactImageFinset_eq_of_pos`.
- Remark 2.1 on sensor particle hits (`main.tex`, lines 152–164):
  `uniformOn_exactImageFinset`, `uniformOn_exactImageFinset_of_pos`.
- Problem (b) & Solution (b) (`main.tex`, lines 142–150, 221–246, Eqs. (4) and (5)):
  `alternating_choose_mul_pow_eq_zero`, `alternating_choose_mul_pow_self`.
-/

public section

namespace Papers.arxiv_2205_04237

open Finset

/-- The finite set of assignments `f : Fin p → Fin r` for which wagon `i` is empty. -/
def emptyWagonSet (p r : ℕ) (i : Fin r) : Finset (Fin p → Fin r) :=
  Finset.univ.filter fun f ↦ ∀ a : Fin p, f a ≠ i

/-- Definitional unfolding of `emptyWagonSet`. -/
theorem emptyWagonSet_def (p r : ℕ) (i : Fin r) :
    emptyWagonSet p r i = Finset.univ.filter fun f ↦ ∀ a : Fin p, f a ≠ i := by
  rfl

@[simp]
theorem mem_emptyWagonSet {p r : ℕ} {i : Fin r} {f : Fin p → Fin r} :
    f ∈ emptyWagonSet p r i ↔ ∀ a : Fin p, f a ≠ i := by
  simp [emptyWagonSet]

/-- The finite set of assignments `f : Fin p → Fin n` occupying exactly `r` wagons. -/
def exactImageFinset (p n r : ℕ) : Finset (Fin p → Fin n) :=
  Finset.univ.filter fun f ↦ (Finset.univ.image f).card = r

/-- Definitional unfolding of `exactImageFinset`. -/
theorem exactImageFinset_def (p n r : ℕ) :
    exactImageFinset p n r = Finset.univ.filter fun f ↦ (Finset.univ.image f).card = r := by
  rfl

@[simp]
theorem mem_exactImageFinset {p n r : ℕ} {f : Fin p → Fin n} :
    f ∈ exactImageFinset p n r ↔ (Finset.univ.image f).card = r := by
  simp [exactImageFinset]

private theorem mem_inf_emptyWagonSet {p r : ℕ} {t : Finset (Fin r)} {f : Fin p → Fin r} :
    f ∈ t.inf (emptyWagonSet p r) ↔ ∀ a : Fin p, f a ∉ t := by
  induction t using Finset.cons_induction with
  | empty =>
    simp
  | cons x s hx ih =>
    rw [Finset.inf_cons, Finset.mem_inter, mem_emptyWagonSet, ih]
    constructor
    · intro ⟨h1, h2⟩ a ha
      rcases Finset.mem_cons.mp ha with rfl | has
      · exact h1 a rfl
      · exact h2 a has
    · intro h
      refine ⟨fun a ha ↦ h a (Finset.mem_cons.mpr (Or.inl ha)), fun a has ↦ ?_⟩
      exact h a (Finset.mem_cons.mpr (Or.inr has))

/-- The number of assignments `Fin p → Fin r` leaving every wagon in `t` empty is
`(r - t.card) ^ p`. -/
theorem card_inf_emptyWagonSet (p r : ℕ) (t : Finset (Fin r)) :
    (t.inf (emptyWagonSet p r)).card = (r - t.card) ^ p := by
  let e : { f : Fin p → Fin r // f ∈ t.inf (emptyWagonSet p r) } ≃
      (Fin p → { b : Fin r // b ∉ t }) :=
    { toFun := fun f a ↦ ⟨f.1 a, mem_inf_emptyWagonSet.mp f.2 a⟩
      invFun := fun g ↦ ⟨fun a ↦ (g a).1, mem_inf_emptyWagonSet.mpr fun a ↦ (g a).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : (t.inf (emptyWagonSet p r)).card =
      Fintype.card (Fin p → { b : Fin r // b ∉ t }) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr e
  rw [hcard, Fintype.card_fun, Fintype.card_fin]
  have hsub : Fintype.card { b : Fin r // b ∉ t } = r - t.card := by
    have hc : Fintype.card { b : Fin r // b ∈ tᶜ } = tᶜ.card := Fintype.card_coe tᶜ
    rw [Finset.card_compl, Fintype.card_fin] at hc
    refine Eq.trans ?_ hc
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun b ↦ by simp)
  rw [hsub]

/-- Nonempty-intersection cardinality formula for `emptyWagonSet`. -/
theorem card_inf'_emptyWagonSet (p r : ℕ) {t : Finset (Fin r)} (ht : t.Nonempty) :
    (t.inf' ht (emptyWagonSet p r)).card = (r - t.card) ^ p := by
  rw [Finset.inf'_eq_inf, card_inf_emptyWagonSet]

/-- Inclusion-exclusion formula for the number of assignments `Fin p → Fin r` that leave at least
one wagon empty. -/
theorem card_biUnion_emptyWagonSet (p r : ℕ) :
    ((Finset.univ.biUnion (emptyWagonSet p r)).card : ℤ) =
      ∑ k ∈ Finset.Icc 1 r,
        (-1 : ℤ) ^ (k - 1) * (r.choose k : ℤ) * ((r - k : ℕ) : ℤ) ^ p := by
  rw [Finset.inclusion_exclusion_card_biUnion (Finset.univ : Finset (Fin r)) (emptyWagonSet p r)]
  have hsum :
      (∑ t : (Finset.univ : Finset (Fin r)).powerset.filter (·.Nonempty),
          (-1 : ℤ) ^ (t.1.card + 1) * ((t.1.inf' (Finset.mem_filter.mp t.2).2
            (emptyWagonSet p r)).card : ℤ)) =
        ∑ t ∈ (Finset.univ : Finset (Fin r)).powerset.filter (·.Nonempty),
          (-1 : ℤ) ^ (t.card - 1) * ((r - t.card : ℕ) : ℤ) ^ p := by
    rw [← Finset.sum_attach (s := (Finset.univ : Finset (Fin r)).powerset.filter (·.Nonempty))
      (f := fun t ↦ (-1 : ℤ) ^ (t.card - 1) * ((r - t.card : ℕ) : ℤ) ^ p)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hne : t.1.Nonempty := (Finset.mem_filter.mp t.2).2
    rw [card_inf'_emptyWagonSet p r hne]
    have hpos : 1 ≤ t.1.card := Finset.Nonempty.card_pos hne
    have hsign : (-1 : ℤ) ^ (t.1.card + 1) = (-1 : ℤ) ^ (t.1.card - 1) := by
      have h1 : t.1.card + 1 = (t.1.card - 1) + 2 := by omega
      rw [h1, pow_add]
      norm_num
    rw [hsign]
    push_cast
    rfl
  rw [hsum]
  have hmaps : ∀ t ∈ (Finset.univ : Finset (Fin r)).powerset.filter (·.Nonempty),
      t.card ∈ Finset.Icc 1 r := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [Finset.mem_Icc]
    exact ⟨Finset.Nonempty.card_pos ht.2, (Finset.card_le_univ t).trans (by simp)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hfilt :
      ((Finset.univ : Finset (Fin r)).powerset.filter (·.Nonempty)).filter (fun t ↦ t.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin r)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨_, hcard⟩
      exact hcard
    · intro hcard
      refine ⟨?_, hcard⟩
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty, Finset.card_empty] at hcard
      rw [Finset.mem_Icc] at hk
      omega
  rw [hfilt]
  have hconst :
      ∑ t ∈ Finset.powersetCard k (Finset.univ : Finset (Fin r)),
          (-1 : ℤ) ^ (t.card - 1) * ((r - t.card : ℕ) : ℤ) ^ p =
        ∑ _t ∈ Finset.powersetCard k (Finset.univ : Finset (Fin r)),
          (-1 : ℤ) ^ (k - 1) * ((r - k : ℕ) : ℤ) ^ p := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [(Finset.mem_powersetCard.mp ht).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- When `1 ≤ p`, the `k = r` term vanishes and the inclusion-exclusion sum stops at `r - 1`. -/
theorem card_biUnion_emptyWagonSet_of_pos {p : ℕ} (hp : 1 ≤ p) (r : ℕ) :
    ((Finset.univ.biUnion (emptyWagonSet p r)).card : ℤ) =
      ∑ k ∈ Finset.Icc 1 (r - 1),
        (-1 : ℤ) ^ (k - 1) * (r.choose k : ℤ) * ((r - k : ℕ) : ℤ) ^ p := by
  rw [card_biUnion_emptyWagonSet]
  cases r with
  | zero =>
    simp
  | succ r =>
    have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : r + 1 ∉ Finset.Icc 1 r := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hpne : p ≠ 0 := by omega
    simp [zero_pow hpne]

/-- The number of surjective functions `Fin p → Fin r` equals
`∑_{k=0}^r (-1)^k * C(r, k) * (r - k)^p`. -/
theorem card_surjective_fin_eq (p r : ℕ) :
    ((Finset.univ.filter fun f : Fin p → Fin r ↦ Function.Surjective f).card : ℤ) =
      ∑ k ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ k * (r.choose k : ℤ) * ((r - k : ℕ) : ℤ) ^ p := by
  have hcompl :
      (Finset.univ.filter fun f : Fin p → Fin r ↦ Function.Surjective f) =
        (Finset.univ.biUnion (emptyWagonSet p r))ᶜ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Finset.mem_biUnion, mem_emptyWagonSet, not_exists, not_forall, not_not]
    rfl
  have hcard :
      ((Finset.univ.filter fun f : Fin p → Fin r ↦ Function.Surjective f).card : ℤ) =
        (r : ℤ) ^ p - ((Finset.univ.biUnion (emptyWagonSet p r)).card : ℤ) := by
    rw [hcompl, Finset.card_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hle : (Finset.univ.biUnion (emptyWagonSet p r)).card ≤ r ^ p := by
      simpa [Fintype.card_fun, Fintype.card_fin] using
        Finset.card_le_univ (Finset.univ.biUnion (emptyWagonSet p r))
    rw [Nat.cast_sub hle]
    push_cast
    rfl
  rw [hcard, card_biUnion_emptyWagonSet]
  have hrange : Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 r := by simp
  rw [hrange, Finset.sum_insert h0not]
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hsign : -((-1 : ℤ) ^ (k - 1)) = (-1 : ℤ) ^ k := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  calc
    -((-1 : ℤ) ^ (k - 1) * (r.choose k : ℤ) * ((r - k : ℕ) : ℤ) ^ p)
        = (-((-1 : ℤ) ^ (k - 1))) * (r.choose k : ℤ) * ((r - k : ℕ) : ℤ) ^ p := by ring
    _ = (-1 : ℤ) ^ k * (r.choose k : ℤ) * ((r - k : ℕ) : ℤ) ^ p := by rw [hsign]

/-- When `1 ≤ p`, the number of surjective functions `Fin p → Fin r` equals
`∑_{k=0}^{r-1} (-1)^k * C(r, k) * (r - k)^p`. -/
theorem card_surjective_fin_eq_of_pos {p : ℕ} (hp : 1 ≤ p) (r : ℕ) :
    ((Finset.univ.filter fun f : Fin p → Fin r ↦ Function.Surjective f).card : ℤ) =
      ∑ k ∈ Finset.range r,
        (-1 : ℤ) ^ k * (r.choose k : ℤ) * ((r - k : ℕ) : ℤ) ^ p := by
  rw [card_surjective_fin_eq, Finset.sum_range_succ]
  have hpne : p ≠ 0 := by omega
  simp [zero_pow hpne]

private theorem card_exactImage_eq_choose_mul_card_surjective (p n r : ℕ) :
    (exactImageFinset p n r).card =
      n.choose r *
        (Finset.univ.filter fun g : Fin p → Fin r ↦ Function.Surjective g).card := by
  have hmaps : ∀ f ∈ exactImageFinset p n r,
      Finset.univ.image f ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)) := by
    intro f hf
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, mem_exactImageFinset.mp hf⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
      ((exactImageFinset p n r).filter fun f ↦ Finset.univ.image f = S).card =
        (Finset.univ.filter fun g : Fin p → Fin r ↦ Function.Surjective g).card := by
    intro S hS
    have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
    let eS : S ≃ Fin r := S.equivFinOfCardEq hScard
    have memS : ∀ (f : { f : Fin p → Fin n //
          f ∈ (exactImageFinset p n r).filter fun f ↦ Finset.univ.image f = S }) (a : Fin p),
        f.1 a ∈ S := fun f a ↦
      (Finset.mem_filter.mp f.2).2.subset (Finset.mem_image_of_mem f.1 (Finset.mem_univ a))
    let e : { f : Fin p → Fin n //
          f ∈ (exactImageFinset p n r).filter fun f ↦ Finset.univ.image f = S } ≃
        { g : Fin p → Fin r //
          g ∈ Finset.univ.filter fun g : Fin p → Fin r ↦ Function.Surjective g } :=
      { toFun := fun f ↦
          ⟨fun a ↦ eS ⟨f.1 a, memS f a⟩, by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun y ↦ ?_⟩
            have himg : Finset.univ.image f.1 = S := (Finset.mem_filter.mp f.2).2
            have hyS : (eS.symm y).1 ∈ Finset.univ.image f.1 :=
              himg.symm.subset (eS.symm y).2
            rcases Finset.mem_image.mp hyS with ⟨a, _, ha⟩
            refine ⟨a, ?_⟩
            dsimp only
            have hsub : (⟨f.1 a, memS f a⟩ : S) = eS.symm y := Subtype.ext ha
            rw [hsub, Equiv.apply_symm_apply]⟩
        invFun := fun g ↦
          ⟨fun a ↦ (eS.symm (g.1 a)).1, by
            have hsurj : Function.Surjective g.1 := (Finset.mem_filter.mp g.2).2
            have himg : Finset.univ.image (fun a ↦ (eS.symm (g.1 a)).1) = S := by
              ext x
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨a, rfl⟩
                exact (eS.symm (g.1 a)).2
              · intro hx
                rcases hsurj (eS ⟨x, hx⟩) with ⟨a, ha⟩
                refine ⟨a, ?_⟩
                rw [ha, Equiv.symm_apply_apply]
            rw [Finset.mem_filter, mem_exactImageFinset]
            exact ⟨by rw [himg, hScard], himg⟩⟩
        left_inv := fun f ↦ by
          apply Subtype.ext
          funext a
          simp
        right_inv := fun g ↦ by
          apply Subtype.ext
          funext a
          simp }
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr e
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Solution to Problem (a): the number of ways for `p` passengers to occupy exactly `r` of `n`
wagons is `C(n, r) * ∑_{k=0}^r (-1)^k * C(r, k) * (r - k)^p`. -/
theorem card_exactImageFinset_eq (p n r : ℕ) :
    ((exactImageFinset p n r).card : ℤ) =
      (n.choose r : ℤ) *
        ∑ k ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ k * (r.choose k : ℤ) * ((r - k : ℕ) : ℤ) ^ p := by
  rw [card_exactImage_eq_choose_mul_card_surjective, Nat.cast_mul, card_surjective_fin_eq]

/-- Solution to Problem (a) for `1 ≤ p`: the number of ways for `p` passengers to occupy exactly
`r` of `n` wagons is `C(n, r) * ∑_{k=0}^{r-1} (-1)^k * C(r, k) * (r - k)^p`. -/
theorem card_exactImageFinset_eq_of_pos {p : ℕ} (hp : 1 ≤ p) (n r : ℕ) :
    ((exactImageFinset p n r).card : ℤ) =
      (n.choose r : ℤ) *
        ∑ k ∈ Finset.range r,
          (-1 : ℤ) ^ k * (r.choose k : ℤ) * ((r - k : ℕ) : ℤ) ^ p := by
  rw [card_exactImage_eq_choose_mul_card_surjective, Nat.cast_mul,
    card_surjective_fin_eq_of_pos hp]

/-- Under the uniform probability distribution on `Fin p → Fin n` (`1 ≤ n`), the uniform measure
has total mass `1` and the probability that `p` particles hit exactly `r` of `n` receivers equals
the occupancy count divided by `n ^ p`. -/
theorem uniformOn_exactImageFinset (p : ℕ) {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin p → Fin n))) Set.univ = 1 ∧
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin p → Fin n))).real
        (exactImageFinset p n r : Set (Fin p → Fin n)) =
      ((n.choose r : ℝ) *
        ∑ k ∈ Finset.range (r + 1),
          (-1 : ℝ) ^ k * (r.choose k : ℝ) * ((r - k : ℕ) : ℝ) ^ p) / (n : ℝ) ^ p := by
  have hne : (Set.univ : Set (Fin p → Fin n)).Nonempty := ⟨fun _ ↦ ⟨0, hn⟩, Set.mem_univ _⟩
  refine ⟨ProbabilityTheory.uniformOn_self Set.finite_univ hne, ?_⟩
  rw [Finset.uniformOn_univ_real_finset, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hcast : ((exactImageFinset p n r).card : ℝ) =
      (n.choose r : ℝ) *
        ∑ k ∈ Finset.range (r + 1),
          (-1 : ℝ) ^ k * (r.choose k : ℝ) * ((r - k : ℕ) : ℝ) ^ p := by
    have h := congrArg (Int.cast (R := ℝ)) (card_exactImageFinset_eq p n r)
    simpa using h
  rw [hcast]
  push_cast
  rfl

/-- Under the uniform probability distribution on `Fin p → Fin n` (`1 ≤ p`, `1 ≤ n`), the
probability that `p` particles hit exactly `r` of `n` receivers equals the `r`-term alternating
occupancy count divided by `n ^ p`. -/
theorem uniformOn_exactImageFinset_of_pos {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) (r : ℕ) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Fin p → Fin n))).real
        (exactImageFinset p n r : Set (Fin p → Fin n)) =
      ((n.choose r : ℝ) *
        ∑ k ∈ Finset.range r,
          (-1 : ℝ) ^ k * (r.choose k : ℝ) * ((r - k : ℕ) : ℝ) ^ p) / (n : ℝ) ^ p := by
  rw [(uniformOn_exactImageFinset p hn r).2, Finset.sum_range_succ]
  have hpne : p ≠ 0 := by omega
  simp [zero_pow hpne]

/-- Reindexing the `r = n` case of `card_exactImageFinset_eq_of_pos` expresses the alternating
power-binomial sum in terms of the number of surjective assignments `Fin p → Fin n`. -/
theorem sum_Icc_alternating_choose_mul_pow_eq_card_exactImage {p n : ℕ} (hp : 1 ≤ p) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) * (n.choose k : ℤ) * (k : ℤ) ^ p =
      (-1 : ℤ) ^ (n - 1) * ((exactImageFinset p n n).card : ℤ) := by
  have h := card_exactImageFinset_eq_of_pos hp n n
  rw [Nat.choose_self, Nat.cast_one, one_mul] at h
  have hreindex :
      ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((n - j : ℕ) : ℤ) ^ p =
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (k : ℤ) ^ p := by
    refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_range] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      have h1 : n - (n - j) = j := by omega
      have h2 : n.choose (n - j) = n.choose j := Nat.choose_symm (by omega)
      rw [h1, h2]
  rw [hreindex] at h
  have hmul :
      (-1 : ℤ) ^ (n - 1) *
          ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (k : ℤ) ^ p =
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) * (n.choose k : ℤ) * (k : ℤ) ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hsign : (-1 : ℤ) ^ (n - 1) * (-1 : ℤ) ^ (n - k) = (-1 : ℤ) ^ (k - 1) := by
      rw [← pow_add]
      have hexp : (n - 1) + (n - k) = (k - 1) + 2 * (n - k) := by omega
      rw [hexp, pow_add, pow_mul]
      norm_num
    calc
      (-1 : ℤ) ^ (n - 1) * ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (k : ℤ) ^ p)
          = ((-1 : ℤ) ^ (n - 1) * (-1 : ℤ) ^ (n - k)) * (n.choose k : ℤ) * (k : ℤ) ^ p := by
            ring
      _ = (-1 : ℤ) ^ (k - 1) * (n.choose k : ℤ) * (k : ℤ) ^ p := by rw [hsign]
  rw [h, hmul]

/-- Solution to Problem (b) when `1 ≤ p < n`: the alternating power-binomial sum vanishes in any
commutative ring. -/
theorem alternating_choose_mul_pow_eq_zero {R : Type*} [CommRing R] {p n : ℕ}
    (hp : 1 ≤ p) (hpn : p < n) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ (k - 1) * (n.choose k : R) * (k : R) ^ p = 0 := by
  have hint :
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) * (n.choose k : ℤ) * (k : ℤ) ^ p = 0 := by
    rw [sum_Icc_alternating_choose_mul_pow_eq_card_exactImage hp]
    have hempty : exactImageFinset p n n = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f hf
      have hcard : (Finset.univ.image f).card = n := mem_exactImageFinset.mp hf
      have hle : (Finset.univ.image f).card ≤ p := by
        calc
          (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin p)).card :=
            Finset.card_image_le
          _ = p := by simp
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
  have hcast := congrArg (Int.cast (R := R)) hint
  simpa using hcast

/-- Solution to Problem (b) when `1 ≤ p = n`: the alternating power-binomial sum equals
`(-1)^(p - 1) * p!` in any commutative ring. -/
theorem alternating_choose_mul_pow_self {R : Type*} [CommRing R] {p : ℕ} (hp : 1 ≤ p) :
    ∑ k ∈ Finset.Icc 1 p, (-1 : R) ^ (k - 1) * (p.choose k : R) * (k : R) ^ p =
      (-1 : R) ^ (p - 1) * (p.factorial : R) := by
  have hint :
      ∑ k ∈ Finset.Icc 1 p, (-1 : ℤ) ^ (k - 1) * (p.choose k : ℤ) * (k : ℤ) ^ p =
        (-1 : ℤ) ^ (p - 1) * (p.factorial : ℤ) := by
    rw [sum_Icc_alternating_choose_mul_pow_eq_card_exactImage hp]
    have hcard : (exactImageFinset p p p).card = p.factorial := by
      let e : { f : Fin p → Fin p // f ∈ exactImageFinset p p p } ≃ Equiv.Perm (Fin p) :=
        { toFun := fun f ↦
            have himg : Finset.univ.image f.1 = Finset.univ :=
              Finset.eq_univ_of_card _ (by simpa using mem_exactImageFinset.mp f.2)
            have hsurj : Function.Surjective f.1 := fun y ↦ by
              have hy : y ∈ Finset.univ.image f.1 := by rw [himg]; exact Finset.mem_univ y
              rcases Finset.mem_image.mp hy with ⟨a, _, ha⟩
              exact ⟨a, ha⟩
            Equiv.ofBijective f.1 ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
          invFun := fun σ ↦
            ⟨σ, by
              rw [mem_exactImageFinset]
              have himg : Finset.univ.image (σ : Fin p → Fin p) = Finset.univ := by
                ext y
                simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
                exact ⟨σ.symm y, σ.apply_symm_apply y⟩
              rw [himg, Finset.card_univ, Fintype.card_fin]⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun σ ↦ by ext x; rfl }
      rw [← Fintype.card_coe]
      simpa [Fintype.card_perm, Fintype.card_fin] using Fintype.card_congr e
    rw [hcard]
  have hcast := congrArg (Int.cast (R := R)) hint
  simpa using hcast

end Papers.arxiv_2205_04237

end
