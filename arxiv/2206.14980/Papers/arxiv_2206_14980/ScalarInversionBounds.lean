module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Kolomeec, Denis Bykov, "On the
   image of an affine subspace under the inverse function within a finite field",
   arXiv:2206.14980 (v1), https://arxiv.org/abs/2206.14980. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_14980.ScalarInversion

import PaperLib.FieldTheory.Finite.NormalBasis
import Mathlib.Tactic.LinearCombination

/-!
# Cardinality Bounds and Nonemptiness for $M_2$ and $M_p$ (`arXiv:2206.14980v1`)

This module formalizes Remark 4 (`main.tex:435-445`) and its consequence (`main.tex:451`) of
Nikolay Kolomeec and Denis Bykov, *On the image of an affine subspace under the inverse function
within a finite field* (`arXiv:2206.14980v1`):

1. **Trace-$1$ and non-square cardinalities (`main.tex:439`)**:
   `natCard_trace_eq_one` and `two_mul_natCard_not_isSquare`.
2. **Subfield-union bound for $n \ge 3$ (`main.tex:441-443`)**:
   `natCard_properSubfieldCompl_compl_lt` and `natCard_properSubfieldCompl_compl_mul_lt`.
3. **Nonemptiness of $M_2$ and $M_p$ (`main.tex:436`)**:
   `setM2_nonempty`, `setMp_nonempty`, and existence of permutations $\sigma_{\alpha, b}$ with no
   proper invariant affine subspaces (`exists_sigmaScalar_no_proper_invariant_affineSubspace`).

## Main declarations

* `Papers.arxiv_2206_14980.natCard_trace_eq_one`,
  `Papers.arxiv_2206_14980.two_mul_natCard_not_isSquare`: exact counts of trace-$1$ elements
  ($p = 2$) and non-squares ($p \neq 2$).
* `Papers.arxiv_2206_14980.natCard_properSubfieldCompl_compl_lt`,
  `Papers.arxiv_2206_14980.natCard_properSubfieldCompl_compl_mul_lt`: strict union bound on
  proper subfields for $n \ge 3$.
* `Papers.arxiv_2206_14980.setM2_nonempty`, `Papers.arxiv_2206_14980.setMp_nonempty`,
  `Papers.arxiv_2206_14980.exists_sigmaScalar_no_proper_invariant_affineSubspace`: nonemptiness
  of $M_2, M_p$ and existence of permutations without proper invariant affine subspaces.

## Source correspondence

* `main.tex` (`arXiv:2206.14980v1`, Section 3, lines 435–451):
  * Remark 4 (lines 435–445): `natCard_trace_eq_one`, `two_mul_natCard_not_isSquare`,
    `natCard_properSubfieldCompl_compl_lt`, `natCard_properSubfieldCompl_compl_mul_lt`,
    `setM2_nonempty`, `setMp_nonempty`
  * Construction consequence (line 451): `exists_sigmaScalar_no_proper_invariant_affineSubspace`

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide notes.
-/

public section

namespace Papers.arxiv_2206_14980

/-! ### Remark 4 (`main.tex:435-445`): Cardinality Bounds and Nonemptiness -/

section Remark4

private lemma geom_sum_mul_nat (x r : ℕ) (hx : 1 ≤ x) :
    (∑ j ∈ Finset.range r, x ^ j) * (x - 1) = x ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hx_pos : 0 < x := by omega
    have hx_pow : 1 ≤ x ^ r := Nat.one_le_pow r x hx_pos
    have hx_pow_succ : 1 ≤ x ^ (r + 1) := Nat.one_le_pow (r + 1) x hx_pos
    rw [Finset.sum_range_succ, add_mul, ih]
    zify [hx, hx_pow, hx_pow_succ]
    rw [pow_succ]
    ring

/-- **Remark 4 (`main.tex:439`)**: in characteristic $2$, the number of trace-$1$ elements in $K$
equals $2^{[K : \mathbb{F}_2] - 1}$. -/
theorem natCard_trace_eq_one (K : Type*) [Field K] [Finite K] [Algebra (ZMod 2) K] :
    Nat.card {x : K // Algebra.trace (ZMod 2) K x = 1} =
      2 ^ (Module.finrank (ZMod 2) K - 1) := by
  rw [FiniteField.natCard_trace_fiber (K := ZMod 2) (L := K) 1, Nat.card_zmod]

/-- **Remark 4 (`main.tex:439`)**: in odd prime characteristic $p \neq 2$, the number of
non-squares in $F$ equals $\frac{1}{2}(|F| - 1)$ (equivalently
$2 \cdot |\{x \in F : \neg \mathrm{IsSquare}\ x\}| = |F| - 1$). -/
theorem two_mul_natCard_not_isSquare {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (F : Type*)
    [Field F] [Finite F] [Algebra (ZMod p) F] :
    2 * Nat.card {x : F // ¬ IsSquare x} = Nat.card F - 1 := by
  classical
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite Fˣ
  let sqHom : Fˣ →* Fˣ := powMonoidHom 2
  have hker_eq : (MonoidHom.ker sqHom : Set Fˣ) = {1, -1} := by
    ext u
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, sqHom, powMonoidHom_apply,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [Units.ext_iff, Units.ext_iff, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
      Units.val_neg, Units.val_one, sq_eq_one_iff]
  have hne_neg : (1 : Fˣ) ≠ -1 := by
    intro h
    have hval : (1 : F) = -1 := congrArg Units.val h
    have h2 : (2 : F) = 0 := by linear_combination hval
    have h2z : ((2 : ℕ) : ZMod p) = 0 :=
      (algebraMap (ZMod p) F).injective (by rw [map_natCast, Nat.cast_two, h2, map_zero])
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
    have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hker_card : Nat.card (MonoidHom.ker sqHom) = 2 := by
    have hfin : (Set.toFinite (MonoidHom.ker sqHom : Set Fˣ)).toFinset = {1, -1} := by
      ext u
      simp [hker_eq]
    have hcoe : Nat.card (MonoidHom.ker sqHom) = Nat.card ↥(MonoidHom.ker sqHom : Set Fˣ) := rfl
    rw [hcoe, Nat.card_eq_fintype_card, ← Set.Finite.card_toFinset (Set.toFinite _), hfin,
      Finset.card_pair hne_neg]
  have hquot : Nat.card (Fˣ ⧸ MonoidHom.ker sqHom) = Nat.card sqHom.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
  have hlag := Subgroup.card_mul_index (MonoidHom.ker sqHom)
  rw [Subgroup.index_eq_card, hker_card, hquot] at hlag
  have hsq_card : Nat.card {u : Fˣ // u ∈ sqHom.range} = Nat.card sqHom.range := rfl
  have hcompl_sum :
      (Finset.univ.filter (fun u : Fˣ ↦ u ∈ sqHom.range)).card +
        (Finset.univ.filter (fun u : Fˣ ↦ u ∉ sqHom.range)).card = Fintype.card Fˣ := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _
    · rw [Finset.disjoint_filter]
      intro u _ h1 h2
      exact h2 h1
  have hrange_fin : (Finset.univ.filter (fun u : Fˣ ↦ u ∈ sqHom.range)).card =
      Nat.card sqHom.range := by
    rw [← hsq_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hnot_fin : (Finset.univ.filter (fun u : Fˣ ↦ u ∉ sqHom.range)).card =
      Nat.card {u : Fˣ // u ∉ sqHom.range} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have heq_units : {x : F // ¬ IsSquare x} ≃ {u : Fˣ // u ∉ sqHom.range} :=
    { toFun := fun ⟨x, hx⟩ ↦
        ⟨Units.mk0 x (fun h0 ↦ hx (h0 ▸ ⟨0, by simp⟩)),
          fun ⟨v, hv⟩ ↦ hx ⟨v, by simpa [sqHom, sq] using (congrArg Units.val hv).symm⟩⟩
      invFun := fun ⟨u, hu⟩ ↦
        ⟨(u : F), fun ⟨y, hy⟩ ↦
          hu ⟨Units.mk0 y (fun h0 ↦ u.ne_zero (by simp [h0] at hy)),
            Units.ext (by simpa [sqHom, sq] using hy.symm)⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Units.ext rfl) }
  have hcard_eq : Nat.card {x : F // ¬ IsSquare x} = Nat.card {u : Fˣ // u ∉ sqHom.range} :=
    Nat.card_congr heq_units
  rw [hcard_eq, ← hnot_fin]
  rw [hrange_fin] at hcompl_sum
  rw [Nat.card_units] at hlag
  have hFx_card : Fintype.card Fˣ = Nat.card F - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units]
  rw [hFx_card] at hcompl_sum
  omega

/-- **Remark 4 (`main.tex:441-443`)**: for $n = [F : \mathbb{F}_p] \ge 3$, the union of all proper
subfields of $F$ satisfies
$|\bigcup_{k \mid n, k < n} \mathbb{F}_{p^k}| < \sum_{j=0}^{n-2} p^j$. -/
theorem natCard_properSubfieldCompl_compl_lt (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Finite F] [Algebra (ZMod p) F] (hn : 3 ≤ Module.finrank (ZMod p) F) :
    Nat.card ↥(properSubfieldCompl p F)ᶜ <
      ∑ j ∈ Finset.range (Module.finrank (ZMod p) F - 1), p ^ j := by
  classical
  let _ := Fintype.ofFinite F
  set n := Module.finrank (ZMod p) F
  let S : Finset F :=
    insert 0 ((Finset.Icc 1 (n - 2)).biUnion fun k ↦
      (Set.toFinite ((IntermediateField.frobeniusPow (ZMod p) F k : Set F) \ {0})).toFinset)
  have hsub : (Set.toFinite (properSubfieldCompl p F)ᶜ).toFinset ⊆ S := by
    intro x hx
    rw [Set.Finite.mem_toFinset, Set.mem_compl_iff, mem_properSubfieldCompl_iff] at hx
    push Not at hx
    rcases hx with ⟨k, hkd, hklt, hxk⟩
    by_cases hx0 : x = 0
    · subst hx0
      exact Finset.mem_insert_self 0 _
    · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩)
      · exact Nat.pos_of_dvd_of_pos hkd (by omega)
      · rcases hkd with ⟨m, hm⟩
        have hm2 : 2 ≤ m := by
          by_contra hlt2
          have hm1 : m = 0 ∨ m = 1 := by omega
          rcases hm1 with rfl | rfl <;> omega
        have h2k : 2 * k ≤ n := by
          change 2 * k ≤ Module.finrank (ZMod p) F
          rw [hm, mul_comm 2 k]
          exact Nat.mul_le_mul_left k hm2
        omega
      · rw [Set.Finite.mem_toFinset]
        exact ⟨hxk, hx0⟩
  have hcard_S : S.card ≤ 1 + ∑ k ∈ Finset.Icc 1 (n - 2), (p ^ k - 1) := by
    have h1 : S.card ≤ 1 + ((Finset.Icc 1 (n - 2)).biUnion fun k ↦
        (Set.toFinite ((IntermediateField.frobeniusPow (ZMod p) F k : Set F) \
          {0})).toFinset).card := by
      rw [add_comm]
      exact Finset.card_insert_le _ _
    refine h1.trans (Nat.add_le_add_left ?_ 1)
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hfin_k : ((Set.toFinite ((IntermediateField.frobeniusPow (ZMod p) F k : Set F) \
        {0})).toFinset).card + 1 ≤
        ((Set.toFinite (IntermediateField.frobeniusPow (ZMod p) F k : Set F)).toFinset).card := by
      rw [← Finset.card_insert_of_notMem (a := (0 : F))]
      · refine Finset.card_le_card fun y hy ↦ ?_
        rw [Set.Finite.mem_toFinset]
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (IntermediateField.frobeniusPow (ZMod p) F k).zero_mem
        · rw [Set.Finite.mem_toFinset] at hy'
          exact hy'.1
      · rw [Set.Finite.mem_toFinset]
        simp
    have hE_card : ((Set.toFinite (IntermediateField.frobeniusPow (ZMod p) F k :
        Set F)).toFinset).card ≤ p ^ k := by
      rw [Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card]
      change Nat.card ↥(IntermediateField.frobeniusPow (ZMod p) F k) ≤ p ^ k
      rw [IntermediateField.natCard_frobeniusPow, Nat.card_zmod]
      have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      exact Nat.pow_le_pow_right hp_pos (Nat.gcd_le_left n (by omega))
    omega
  have hstrict : 1 + ∑ k ∈ Finset.Icc 1 (n - 2), (p ^ k - 1) <
      1 + ∑ k ∈ Finset.Icc 1 (n - 2), p ^ k := by
    have hlt_sum : ∑ k ∈ Finset.Icc 1 (n - 2), (p ^ k - 1) <
        ∑ k ∈ Finset.Icc 1 (n - 2), p ^ k := by
      refine Finset.sum_lt_sum (fun k _ ↦ Nat.sub_le _ _)
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      rw [pow_one]
      omega
    omega
  have hsum_range : 1 + ∑ k ∈ Finset.Icc 1 (n - 2), p ^ k = ∑ j ∈ Finset.range (n - 1), p ^ j := by
    have hIcc : Finset.Icc 1 (n - 2) = (Finset.range (n - 2)).image (· + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      refine ⟨fun ⟨hk1, hk2⟩ ↦ ⟨k - 1, by omega, by omega⟩, ?_⟩
      rintro ⟨j, hj, rfl⟩
      omega
    rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ by omega)]
    have hrange : n - 1 = (n - 2) + 1 := by omega
    rw [hrange, Finset.sum_range_succ', pow_zero, add_comm]
  have hcompl_card : Nat.card ↥(properSubfieldCompl p F)ᶜ =
      (Set.toFinite (properSubfieldCompl p F)ᶜ).toFinset.card := by
    rw [Nat.card_eq_fintype_card, Set.Finite.card_toFinset]
  calc
    Nat.card ↥(properSubfieldCompl p F)ᶜ
        = (Set.toFinite (properSubfieldCompl p F)ᶜ).toFinset.card := hcompl_card
    _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ 1 + ∑ k ∈ Finset.Icc 1 (n - 2), (p ^ k - 1) := hcard_S
    _ < 1 + ∑ k ∈ Finset.Icc 1 (n - 2), p ^ k := hstrict
    _ = ∑ j ∈ Finset.range (n - 1), p ^ j := hsum_range

/-- **Remark 4 (`main.tex:443`)**: cleared-denominator geometric-sum bound for $n \ge 3$,
$(p - 1) \cdot |\bigcup_{k \mid n, k < n} \mathbb{F}_{p^k}| < p^{n - 1} - 1$. -/
theorem natCard_properSubfieldCompl_compl_mul_lt (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Finite F] [Algebra (ZMod p) F] (hn : 3 ≤ Module.finrank (ZMod p) F) :
    (p - 1) * Nat.card ↥(properSubfieldCompl p F)ᶜ < p ^ (Module.finrank (ZMod p) F - 1) - 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hlt := natCard_properSubfieldCompl_compl_lt p F hn
  have hmul : (p - 1) * Nat.card ↥(properSubfieldCompl p F)ᶜ <
      (p - 1) * ∑ j ∈ Finset.range (Module.finrank (ZMod p) F - 1), p ^ j :=
    Nat.mul_lt_mul_of_pos_left hlt (by omega)
  have hgeom : (∑ j ∈ Finset.range (Module.finrank (ZMod p) F - 1), p ^ j) * (p - 1) =
      p ^ (Module.finrank (ZMod p) F - 1) - 1 :=
    geom_sum_mul_nat p _ (by omega)
  linarith

/-- **Remark 4 (`main.tex:436`)**: the set $M_2 = \{x \in \mathcal{S}(K) : \mathrm{tr}(x) = 1\}$
is nonempty for every finite field $K$ of characteristic $2$. -/
theorem setM2_nonempty (K : Type*) [Field K] [Finite K] [Algebra (ZMod 2) K] :
    (setM2 K).Nonempty := by
  rcases FiniteField.exists_isNormalElement (ZMod 2) K with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  rw [mem_setM2_iff, mem_properSubfieldCompl_iff_pow_ne_self]
  refine ⟨fun k hkd hklt ↦ ?_, ?_⟩
  · have hk_pos : 0 < k := by
      have hn_pos : 0 < Module.finrank (ZMod 2) K := Module.finrank_pos
      by_contra hk0
      have hk_zero : k = 0 := Nat.eq_zero_of_not_pos hk0
      rw [hk_zero, zero_dvd_iff] at hkd
      omega
    intro hpow
    have horb : FiniteField.frobeniusOrbitTuple (ZMod 2) K (Module.finrank (ZMod 2) K) x ⟨k, hklt⟩ =
        FiniteField.frobeniusOrbitTuple (ZMod 2) K (Module.finrank (ZMod 2) K) x
          ⟨0, Module.finrank_pos⟩ := by
      rw [FiniteField.frobeniusOrbitTuple_apply, FiniteField.frobeniusOrbitTuple_apply,
        ZMod.card, pow_zero, pow_one, hpow]
    exact hk_pos.ne' (congrArg Fin.val (hx.injective_frobeniusOrbitTuple (ZMod 2) horb))
  · have hz2_ne : ∀ t : ZMod 2, t ≠ 0 ↔ t = 1 := by decide
    exact (hz2_ne _).mp (hx.trace_ne_zero (ZMod 2))

/-- **Remark 4 (`main.tex:436`)**: the set
$M_p = \{x \in \mathcal{S}(F) : \neg \mathrm{IsSquare}\ x\}$ is nonempty for every finite field $F$
of odd prime characteristic $p \neq 2$. -/
theorem setMp_nonempty {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod p) F] :
    (setMp p F).Nonempty := by
  let _ := Fintype.ofFinite Fˣ
  rcases IsCyclic.exists_generator (α := Fˣ) with ⟨g, hg⟩
  refine ⟨(g : F), ?_⟩
  rw [mem_setMp_iff]
  refine ⟨units_generator_mem_properSubfieldCompl hg, fun hsq ↦ ?_⟩
  rcases hsq with ⟨y, hy⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hy
    exact g.ne_zero hy
  set u : Fˣ := Units.mk0 y hy0
  have hgu : g = u ^ 2 := Units.ext (by simpa [u, sq] using hy)
  have hodd_p : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have hcardF : Nat.card F = p ^ Module.finrank (ZMod p) F := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := F), Nat.card_zmod]
  have hodd_F : Odd (Nat.card F) := hcardF ▸ hodd_p.pow
  have hcard_units : Nat.card Fˣ = Nat.card F - 1 := Nat.card_units F
  have heven_units : 2 * (Nat.card Fˣ / 2) = Nat.card Fˣ := by
    rcases hodd_F with ⟨m, hm⟩
    omega
  have hpow_one : g ^ (Nat.card Fˣ / 2) = 1 := by
    rw [hgu, ← pow_mul, heven_units, Nat.card_eq_fintype_card, pow_card_eq_one]
  have hdvd : Nat.card Fˣ ∣ Nat.card Fˣ / 2 := by
    have hdvd' : orderOf g ∣ Nat.card Fˣ / 2 := orderOf_dvd_of_pow_eq_one hpow_one
    rwa [orderOf_eq_card_of_forall_mem_zpowers hg] at hdvd'
  have hp_ge : 3 ≤ p := by
    have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hF_ge : 3 ≤ Nat.card F := by
    calc
      3 ≤ p ^ 1 := by simpa using hp_ge
      _ ≤ p ^ Module.finrank (ZMod p) F := Nat.pow_le_pow_right (by omega) Module.finrank_pos
      _ = Nat.card F := hcardF.symm
  have hle : Nat.card Fˣ ≤ Nat.card Fˣ / 2 := Nat.le_of_dvd (by omega) hdvd
  omega

/-- **Consequence (`main.tex:451`)**: for every finite field $F$ of prime characteristic $p$, there
exist $\alpha, b \in F^\times$ such that the permutation $\sigma_{\alpha, b} : F \to F$ has no
nonempty invariant affine $\mathbb{F}_p$-subspaces except `⊤`. -/
theorem exists_sigmaScalar_no_proper_invariant_affineSubspace (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Finite F] [Algebra (ZMod p) F] :
    ∃ α b : F, α ≠ 0 ∧ b ≠ 0 ∧
      ∀ U : AffineSubspace (ZMod p) F, (U : Set F).Nonempty →
        Set.MapsTo (sigmaScalar α b) (U : Set F) (U : Set F) → U = ⊤ := by
  by_cases hp2 : p = 2
  · subst hp2
    rcases setM2_nonempty F with ⟨α, hα⟩
    rw [mem_setM2_iff] at hα
    have hα0 : α ≠ 0 := by
      rintro rfl
      have htr : Algebra.trace (ZMod 2) F (0 : F) = 1 := hα.2
      rw [map_zero] at htr
      exact zero_ne_one htr
    refine ⟨α, 1, hα0, one_ne_zero, ?_⟩
    rw [th_invAlphaB_two hα0 one_ne_zero, mem_setM2_iff]
    simpa using hα
  · rcases setMp_nonempty hp2 F with ⟨m, hm⟩
    rw [mem_setMp_iff] at hm
    have h4 : (4 : F)⁻¹ = ((2 : F)⁻¹) ^ 2 := by
      have h4eq : (4 : F) = (2 : F) ^ 2 := by norm_num
      rw [h4eq, inv_pow]
    have hα0 : m - (4 : F)⁻¹ ≠ 0 := fun hsub ↦
      hm.2 ⟨(2 : F)⁻¹, by rw [← sq, ← h4, sub_eq_zero.mp hsub]⟩
    refine ⟨m - (4 : F)⁻¹, 1, hα0, one_ne_zero, ?_⟩
    rw [th_invAlphaB_ne_two hp2 hα0 one_ne_zero, mem_setMp_iff]
    simpa using hm

end Remark4

end Papers.arxiv_2206_14980
