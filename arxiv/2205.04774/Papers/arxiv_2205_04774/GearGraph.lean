module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazumasa Shinagawa, Kengo Miyamoto,
   "Automorphism Shuffles for Graphs and Hypergraphs and Its Applications", arXiv:2205.04774
   (v1), https://arxiv.org/abs/2205.04774, DOI: https://doi.org/10.1587/transfun.2022CIP0020.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04774.ShufflesAndDigraphs
public import Mathlib.Data.Nat.ModEq

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Cyclic Group Shuffles and Gear Graphs

Formalization of the definitions and foundational results of Section 4
(`04_CyclicGroupShuffle.tex`) of `arXiv:2205.04774v1` under
standard Lean axioms:

1. Cyclic group shuffles (`cyclicGroupShufflePMF`) and uniformity over `Subgroup.zpowers g`
   (`isUniformClosedShuffle_cyclicGroupShufflePMF`).
2. Generalized non-coprime Chinese remainder theorem for lists (`exists_modEq_two_of_modEq_gcd`,
   `gcd_lcm_eq_lcm_gcd`, `exists_forall_modEq_list`).
3. Length-sorted cycle decompositions (`SortedCycleDecomp`, `nonempty_sortedCycleDecomp`) and the
   gear graph `Q(g)` (`GearVertex`, `GearEdge`, `instQuiverGearVertex`).
4. Containment `Subgroup.zpowers g ≤ QuiverAut₀ (GearVertex d)`
   (`zpowers_le_quiverAut₀_gearQuiver`) and structural edge lemmas.

See `Papers/arxiv-2205.04774/GearGraphAut.lean` for the sharp automorphism characterization of
`Q(g)` and the unconditional fixed-point-repaired gear graph `Q'(g)`, and
`Papers/arxiv-2205.04774/GearGraphExamples.lean` for Examples 4.1–4.2 and counterexamples.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2205_04774

/-! ### 1. Cyclic group shuffles -/

section CyclicGroupShuffle

/-- The `⟨g⟩`-cyclic group shuffle: the uniform closed shuffle over the cyclic subgroup generated
by `g`. -/
noncomputable def cyclicGroupShufflePMF {V : Type*} [Fintype V] (g : Equiv.Perm V) :
    PMF (Equiv.Perm V) :=
  uniformSubgroupPMF (Subgroup.zpowers g)

lemma cyclicGroupShufflePMF_def {V : Type*} [Fintype V] (g : Equiv.Perm V) :
    cyclicGroupShufflePMF g = uniformSubgroupPMF (Subgroup.zpowers g) :=
  rfl

theorem isUniformClosedShuffle_cyclicGroupShufflePMF {V : Type*} [Fintype V]
    (g : Equiv.Perm V) :
    IsUniformClosedShuffle (cyclicGroupShufflePMF g) (Subgroup.zpowers g) :=
  (isUniformClosedShuffle_iff _ _).mpr rfl

end CyclicGroupShuffle

/-! ### 2. Generalized non-coprime Chinese remainder theorem for lists -/

section NonCoprimeCRT

/-- Two-modulus non-coprime Chinese remainder theorem: if `a ≡ b [MOD Nat.gcd m n]`, there exists
`x : ℕ` simultaneously congruent to `a` modulo `m` and `b` modulo `n`. -/
theorem exists_modEq_two_of_modEq_gcd {a b m n : ℕ} (h : a ≡ b [MOD Nat.gcd m n]) :
    ∃ x : ℕ, x ≡ a [MOD m] ∧ x ≡ b [MOD n] := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨a, Nat.ModEq.refl a, by simpa using h⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨b, by simpa using h.symm, Nat.ModEq.refl b⟩
  have hd : (Nat.gcd m n : ℤ) ∣ (b : ℤ) - (a : ℤ) :=
    Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h)
  obtain ⟨q, hq⟩ := hd
  have hbez : (Nat.gcd m n : ℤ) = (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n :=
    Nat.gcd_eq_gcd_ab m n
  let z : ℤ := (a : ℤ) + (m : ℤ) * (Nat.gcdA m n * q)
  have hzm : (m : ℤ) ∣ z - (a : ℤ) := ⟨Nat.gcdA m n * q, by dsimp [z]; ring⟩
  have hzn : (n : ℤ) ∣ z - (b : ℤ) := by
    refine ⟨-(Nat.gcdB m n * q), ?_⟩
    have hdiff : (b : ℤ) - (a : ℤ) =
        (m : ℤ) * (Nat.gcdA m n * q) + (n : ℤ) * (Nat.gcdB m n * q) := by
      rw [hq, hbez]; ring
    dsimp [z]; linarith
  let M : ℕ := m * n
  have hM_pos : (0 : ℤ) < M :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn))
  let x : ℕ := (z % (M : ℤ)).toNat
  have hx_cast : (x : ℤ) = z % (M : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hM_pos.ne')
  have hMx : (M : ℤ) ∣ z - (x : ℤ) := by
    refine ⟨z / (M : ℤ), ?_⟩
    have hdiv := Int.emod_add_mul_ediv z (M : ℤ)
    rw [← hx_cast] at hdiv
    linarith
  have hmx : (m : ℤ) ∣ z - (x : ℤ) := dvd_trans ⟨(n : ℤ), rfl⟩ hMx
  have hnx : (n : ℤ) ∣ z - (x : ℤ) := dvd_trans ⟨(m : ℤ), mul_comm (m : ℤ) (n : ℤ)⟩ hMx
  refine ⟨x, Int.natCast_modEq_iff.mp ?_, Int.natCast_modEq_iff.mp ?_⟩
  · have hsub : (m : ℤ) ∣ (a : ℤ) - (x : ℤ) := by
      have := dvd_sub hmx hzm; convert this using 1; ring
    exact Int.modEq_iff_dvd.mpr hsub
  · have hsub : (n : ℤ) ∣ (b : ℤ) - (x : ℤ) := by
      have := dvd_sub hnx hzn; convert this using 1; ring
    exact Int.modEq_iff_dvd.mpr hsub

private theorem gcd_lcm_distrib_right (a b m : ℕ) :
    Nat.gcd (Nat.lcm a b) m = Nat.lcm (Nat.gcd a m) (Nat.gcd b m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Nat.lcm_eq_left (Nat.gcd_dvd_right b m)]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [Nat.lcm_eq_right (Nat.gcd_dvd_right a m)]
  have hlcm_ab : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  have hg_am : Nat.gcd a m ≠ 0 := Nat.gcd_ne_zero_left ha
  have hg_bm : Nat.gcd b m ≠ 0 := Nat.gcd_ne_zero_left hb
  have hlhs : Nat.gcd (Nat.lcm a b) m ≠ 0 := Nat.gcd_ne_zero_left hlcm_ab
  have hrhs : Nat.lcm (Nat.gcd a m) (Nat.gcd b m) ≠ 0 := Nat.lcm_ne_zero hg_am hg_bm
  apply Nat.factorization_inj hlhs hrhs
  ext p
  rw [Nat.factorization_gcd hlcm_ab hm, Nat.factorization_lcm ha hb,
    Nat.factorization_lcm hg_am hg_bm, Nat.factorization_gcd ha hm, Nat.factorization_gcd hb hm]
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  omega

/-- Distributivity of `Nat.gcd (·) m` over `List.foldr Nat.lcm 1`. -/
theorem gcd_lcm_eq_lcm_gcd (l : List ℕ) (m : ℕ) :
    Nat.gcd (l.foldr Nat.lcm 1) m = (l.map (Nat.gcd · m)).foldr Nat.lcm 1 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldr_cons, List.map_cons]
    rw [gcd_lcm_distrib_right, ih]

private theorem dvd_foldr_lcm {l : List ℕ} {d : ℕ} (hd : d ∈ l) : d ∣ l.foldr Nat.lcm 1 := by
  induction l with
  | nil => simp at hd
  | cons a tl ih =>
    simp only [List.mem_cons] at hd
    simp only [List.foldr_cons]
    rcases hd with rfl | hd
    · exact Nat.dvd_lcm_left d _
    · exact dvd_trans (ih hd) (Nat.dvd_lcm_right a _)

private theorem foldr_lcm_dvd {l : List ℕ} {M : ℕ} (h : ∀ d ∈ l, d ∣ M) :
    l.foldr Nat.lcm 1 ∣ M := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldr_cons]
    exact Nat.lcm_dvd (h a List.mem_cons_self) (ih fun d hd ↦ h d (List.mem_cons_of_mem a hd))

/-- Generalized non-coprime Chinese remainder theorem for arbitrary-length lists of moduli and
remainders satisfying pairwise `gcd` compatibility. -/
theorem exists_forall_modEq_list (ms rs : List ℕ) (hlen : ms.length = rs.length)
    (hcompat : ∀ i j (hi : i < ms.length) (hj : j < ms.length),
      rs[i] ≡ rs[j] [MOD Nat.gcd ms[i] ms[j]]) :
    ∃ x : ℕ, ∀ i (hi : i < ms.length), x ≡ rs[i] [MOD ms[i]] := by
  induction ms generalizing rs with
  | nil => exact ⟨0, fun _ hi ↦ by simp at hi⟩
  | cons m₀ tl ih =>
    cases rs with
    | nil => simp at hlen
    | cons r₀ rtl =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hcompat_tl : ∀ i j (hi : i < tl.length) (hj : j < tl.length),
          rtl[i] ≡ rtl[j] [MOD Nat.gcd tl[i] tl[j]] := fun i j hi hj ↦
        hcompat (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
      obtain ⟨x_tl, hx_tl⟩ := ih rtl hlen hcompat_tl
      let M := tl.foldr Nat.lcm 1
      have hx_r₀ : x_tl ≡ r₀ [MOD Nat.gcd m₀ M] := by
        rw [Nat.gcd_comm, gcd_lcm_eq_lcm_gcd, Nat.modEq_iff_dvd]
        refine Int.natCast_dvd.mpr (foldr_lcm_dvd fun d hd ↦ ?_)
        rw [List.mem_map] at hd
        obtain ⟨m_i, hm_i, rfl⟩ := hd
        rw [List.mem_iff_getElem] at hm_i
        obtain ⟨i, hi, rfl⟩ := hm_i
        have h1 : x_tl ≡ rtl[i] [MOD Nat.gcd tl[i] m₀] :=
          (hx_tl i hi).of_dvd (Nat.gcd_dvd_left tl[i] m₀)
        have h2 : rtl[i] ≡ r₀ [MOD Nat.gcd tl[i] m₀] :=
          hcompat (i + 1) 0 (Nat.succ_lt_succ hi) (Nat.zero_lt_succ _)
        exact Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp (h1.trans h2))
      obtain ⟨x, hxm₀, hxM⟩ := exists_modEq_two_of_modEq_gcd hx_r₀.symm
      refine ⟨x, fun i hi ↦ ?_⟩
      cases i with
      | zero => exact hxm₀
      | succ j =>
        have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
        have hdvd : tl[j] ∣ M := dvd_foldr_lcm (List.getElem_mem hj)
        exact (hxM.of_dvd hdvd).trans (hx_tl j hj)

end NonCoprimeCRT

/-! ### 3. Cycle decomposition and the gear graph `Q(g)` -/

section GearGraphDef

/-- A decomposition of a permutation `g` on a finite type `V` into `numCycles` disjoint directed
cycles ordered by non-decreasing cycle length `len`. -/
structure SortedCycleDecomp {V : Type*} [Fintype V] (g : Equiv.Perm V) where
  /-- Number of disjoint cycles in the decomposition. -/
  numCycles : ℕ
  /-- Length of the `k`-th cycle. -/
  len : Fin numCycles → ℕ
  /-- Every cycle has positive length. -/
  len_pos : ∀ k, 0 < len k
  /-- Cycle lengths are ordered non-decreasingly. -/
  len_mono : Monotone len
  /-- Bijection identifying each vertex with its cycle index and position within that cycle. -/
  coord : V ≃ Σ k : Fin numCycles, Fin (len k)
  /-- Action of `g` increments the cycle position modulo the cycle length. -/
  coord_apply : ∀ v, coord (g v) =
    ⟨(coord v).1, ⟨((coord v).2.1 + 1) % len (coord v).1, Nat.mod_lt _ (len_pos _)⟩⟩

section DecompHelpers

variable {V : Type*} [Fintype V] {g : Equiv.Perm V} (d : SortedCycleDecomp g)

/-- Cycle index of vertex `v` in `d`. -/
def cyc (v : V) : Fin d.numCycles := (d.coord v).1

lemma cyc_def (v : V) : cyc d v = (d.coord v).1 := rfl

/-- Position of vertex `v` within its cycle in `d`. -/
def pos (v : V) : ℕ := (d.coord v).2.1

lemma pos_def (v : V) : pos d v = (d.coord v).2.1 := rfl

/-- Length of the cycle containing `v` in `d`. -/
def cycLen (v : V) : ℕ := d.len (cyc d v)

lemma cycLen_def (v : V) : cycLen d v = d.len (cyc d v) := rfl

lemma pos_lt (v : V) : pos d v < cycLen d v := (d.coord v).2.2

lemma cycLen_pos (v : V) : 0 < cycLen d v := d.len_pos (cyc d v)

lemma cyc_g (v : V) : cyc d (g v) = cyc d v := by
  dsimp only [cyc]; rw [d.coord_apply]

lemma pos_g (v : V) : pos d (g v) = (pos d v + 1) % cycLen d v := by
  dsimp only [pos, cycLen, cyc]; rw [d.coord_apply]

lemma cyc_pow (r : ℕ) (v : V) : cyc d ((g ^ r) v) = cyc d v := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply, cyc_g, ih]

lemma pos_pow (r : ℕ) (v : V) : pos d ((g ^ r) v) = (pos d v + r) % cycLen d v := by
  induction r generalizing v with
  | zero => simp [Nat.mod_eq_of_lt (pos_lt d v)]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pos_g, ih]
    dsimp only [cycLen]
    rw [cyc_pow, Nat.mod_add_mod, ← Nat.add_assoc]

lemma eq_of_cyc_pos {u w : V} (hc : cyc d u = cyc d w) (hp : pos d u = pos d w) : u = w := by
  apply d.coord.injective
  exact Sigma.ext hc ((Fin.heq_ext_iff (congrArg d.len hc)).mpr hp)

lemma fixed_iff_cycLen_eq_one (v : V) : g v = v ↔ cycLen d v = 1 := by
  constructor
  · intro hv
    have hp := pos_g d v
    rw [hv] at hp
    have hlt := pos_lt d v
    have hlen := cycLen_pos d v
    by_contra hne
    have hge : 2 ≤ cycLen d v := by omega
    by_cases hwrap : pos d v + 1 < cycLen d v
    · rw [Nat.mod_eq_of_lt hwrap] at hp
      omega
    · have heq : pos d v + 1 = cycLen d v := by omega
      rw [heq, Nat.mod_self] at hp
      omega
  · intro h1
    apply eq_of_cyc_pos d (cyc_g d v)
    rw [pos_g, h1]
    have hlt := pos_lt d v
    rw [h1] at hlt
    omega

end DecompHelpers

section CycleExistence

private def cyclePowFun {V : Type*} (g : Equiv.Perm V) (v₀ : V) (L : ℕ)
    (i : Fin L) : {v : V // Quotient.mk (Equiv.Perm.SameCycle.setoid g) v =
      Quotient.mk (Equiv.Perm.SameCycle.setoid g) v₀} :=
  ⟨(g ^ i.1) v₀, Quotient.sound (s := Equiv.Perm.SameCycle.setoid g) ⟨-(i.1 : ℤ), by simp⟩⟩

private theorem cyclePowFun_injective {V : Type*} [Fintype V]
    (g : Equiv.Perm V) (v₀ : V)
    [DecidablePred fun v : V ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid g) v =
      Quotient.mk (Equiv.Perm.SameCycle.setoid g) v₀] :
    Function.Injective (cyclePowFun g v₀
      (Finset.univ.filter fun v : V ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid g) v =
        Quotient.mk (Equiv.Perm.SameCycle.setoid g) v₀).card) := by
  classical
  let s := Equiv.Perm.SameCycle.setoid g
  let S := Finset.univ.filter fun v : V ↦ Quotient.mk s v = Quotient.mk s v₀
  intro i j hij
  by_contra hne
  have hij_ne : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
  suffices hstep : ∀ a b : Fin S.card,
      cyclePowFun g v₀ S.card a = cyclePowFun g v₀ S.card b → a.1 < b.1 → False by
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · exact False.elim (hstep i j hij hlt)
    · exact False.elim (hstep j i hij.symm hgt)
  intro a b hab hab_lt
  have heq : (g ^ a.1) v₀ = (g ^ b.1) v₀ := congrArg Subtype.val hab
  let p := b.1 - a.1
  have hp_pos : 0 < p := by omega
  have ha_lt : a.1 < S.card := a.2
  have hb_lt : b.1 < S.card := b.2
  have hp_lt : p < S.card := by omega
  have hperiod : (g ^ p) v₀ = v₀ := by
    have hb_split : b.1 = a.1 + p := by omega
    rw [hb_split, pow_add, Equiv.Perm.mul_apply] at heq
    exact (g ^ a.1).injective heq.symm
  have hpow_mod : ∀ m : ℕ, (g ^ m) v₀ = (g ^ (m % p)) v₀ := by
    intro m
    conv_lhs => rw [← Nat.div_add_mod m p, add_comm, pow_add, Equiv.Perm.mul_apply]
    have hmul : ∀ q : ℕ, (g ^ (p * q)) v₀ = v₀ := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ih, hperiod]
    rw [hmul]
  have hsub : S ⊆ Finset.univ.image (fun r : Fin p ↦ (g ^ r.1) v₀) := by
    intro w hw
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨z, hz⟩ := Quotient.exact (s := s) hw
    have hw_eq : (g ^ (-z)) v₀ = w := by
      rw [← hz, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        Equiv.Perm.coe_one, id_eq]
    have hord_pos : 0 < orderOf g := orderOf_pos_iff.mpr (isOfFinOrder_of_finite g)
    let m : ℕ := ((-z) % (orderOf g : ℤ)).toNat
    have hm_cast : (m : ℤ) = (-z) % (orderOf g : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg (-z) (Nat.cast_ne_zero.mpr hord_pos.ne'))
    have hz_eq : (g ^ (-z)) v₀ = (g ^ m) v₀ := by
      rw [← zpow_natCast, hm_cast, zpow_mod_orderOf]
    rw [← hw_eq, hz_eq, hpow_mod m]
    exact Finset.mem_image.mpr ⟨⟨m % p, Nat.mod_lt m hp_pos⟩, Finset.mem_univ _, rfl⟩
  have hcard_le : S.card ≤ p := by
    calc S.card ≤ (Finset.univ.image (fun r : Fin p ↦ (g ^ r.1) v₀)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_image_le
      _ = p := Finset.card_fin p
  omega

private noncomputable def cyclePowEquiv {V : Type*} [Fintype V]
    (g : Equiv.Perm V) (v₀ : V)
    [DecidablePred fun v : V ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid g) v =
      Quotient.mk (Equiv.Perm.SameCycle.setoid g) v₀] :
    Fin (Finset.univ.filter fun v : V ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid g) v =
      Quotient.mk (Equiv.Perm.SameCycle.setoid g) v₀).card ≃
      {v : V // Quotient.mk (Equiv.Perm.SameCycle.setoid g) v =
        Quotient.mk (Equiv.Perm.SameCycle.setoid g) v₀} := by
  refine Equiv.ofBijective (cyclePowFun g v₀ _) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨cyclePowFun_injective g v₀, ?_⟩
  simp [Fintype.card_subtype]

private theorem cyclePowEquiv_symm_g {V : Type*} [Fintype V]
    (g : Equiv.Perm V) (v₀ : V)
    [DecidablePred fun v : V ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid g) v =
      Quotient.mk (Equiv.Perm.SameCycle.setoid g) v₀]
    (w : {v : V // Quotient.mk (Equiv.Perm.SameCycle.setoid g) v =
      Quotient.mk (Equiv.Perm.SameCycle.setoid g) v₀}) :
    let L := (Finset.univ.filter fun v : V ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid g) v =
      Quotient.mk (Equiv.Perm.SameCycle.setoid g) v₀).card
    have hL : 0 < L := Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    (cyclePowEquiv g v₀).symm ⟨g w.1,
      (Quotient.sound (s := Equiv.Perm.SameCycle.setoid g) ⟨(-1 : ℤ), by simp⟩).trans w.2⟩ =
      ⟨(((cyclePowEquiv g v₀).symm w).1 + 1) % L, Nat.mod_lt _ hL⟩ := by
  intro L hL
  set i := (cyclePowEquiv g v₀).symm w
  have hi : (g ^ i.1) v₀ = w.1 := congrArg Subtype.val ((cyclePowEquiv g v₀).apply_symm_apply w)
  have hpowL : (g ^ L) v₀ = v₀ := by
    let target : {v : V // Quotient.mk (Equiv.Perm.SameCycle.setoid g) v =
        Quotient.mk (Equiv.Perm.SameCycle.setoid g) v₀} :=
      ⟨(g ^ L) v₀, Quotient.sound (s := Equiv.Perm.SameCycle.setoid g) ⟨-(L : ℤ), by simp⟩⟩
    set j := (cyclePowEquiv g v₀).symm target
    have hj : (g ^ j.1) v₀ = (g ^ L) v₀ :=
      congrArg Subtype.val ((cyclePowEquiv g v₀).apply_symm_apply target)
    by_cases hj0 : j.1 = 0
    · rw [hj0, pow_zero, Equiv.Perm.coe_one, id_eq] at hj; exact hj.symm
    · exfalso
      have hp_pos : 0 < L - j.1 := by omega
      have hp_lt : L - j.1 < L := by omega
      have heq0 : cyclePowFun g v₀ L ⟨L - j.1, hp_lt⟩ = cyclePowFun g v₀ L ⟨0, hL⟩ := by
        apply Subtype.ext
        change (g ^ (L - j.1)) v₀ = (g ^ 0) v₀
        rw [pow_zero, Equiv.Perm.coe_one, id_eq]
        apply (g ^ j.1).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt j.2), hj]
      have hcontra := cyclePowFun_injective g v₀ heq0
      have : L - j.1 = 0 := congrArg Fin.val hcontra
      omega
  apply (cyclePowEquiv g v₀).injective
  rw [(cyclePowEquiv g v₀).apply_symm_apply]
  apply Subtype.ext
  change g w.1 = (g ^ (((i.1 + 1) % L))) v₀
  rw [← hi, ← Equiv.Perm.mul_apply, ← pow_succ']
  by_cases hwrap : i.1 + 1 < L
  · rw [Nat.mod_eq_of_lt hwrap]
  · have heqL : i.1 + 1 = L := by omega
    rw [heqL, Nat.mod_self, pow_zero, Equiv.Perm.coe_one, id_eq, hpowL]

/-- Every permutation on a finite type admits a length-sorted cycle decomposition. -/
theorem nonempty_sortedCycleDecomp {V : Type*} [Fintype V]
    (g : Equiv.Perm V) : Nonempty (SortedCycleDecomp g) := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  let s := Equiv.Perm.SameCycle.setoid g
  let Q := Quotient s
  let orbitCard (q : Q) : ℕ := (Finset.univ.filter fun v : V ↦ Quotient.mk s v = q).card
  have horbit_pos (q : Q) : 0 < orbitCard q :=
    Finset.card_pos.mpr ⟨Quotient.out q,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.out_eq q⟩⟩
  let e₀ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let σ : Equiv.Perm (Fin (Fintype.card Q)) :=
    Tuple.sort fun k : Fin (Fintype.card Q) ↦ orbitCard (e₀.symm k)
  let eQ : Fin (Fintype.card Q) ≃ Q := σ.trans e₀.symm
  have hmono : Monotone fun k : Fin (Fintype.card Q) ↦ orbitCard (eQ k) :=
    Tuple.monotone_sort fun k : Fin (Fintype.card Q) ↦ orbitCard (e₀.symm k)
  let rep (k : Fin (Fintype.card Q)) : V := Quotient.out (eQ k)
  have hrep_eq (k : Fin (Fintype.card Q)) : Quotient.mk s (rep k) = eQ k := Quotient.out_eq (eQ k)
  have hlen_eq (k : Fin (Fintype.card Q)) :
      (Finset.univ.filter fun v : V ↦ Quotient.mk s v = Quotient.mk s (rep k)).card =
        orbitCard (eQ k) := by
    simp only [orbitCard, hrep_eq]
  let fiberEquiv (k : Fin (Fintype.card Q)) :
      {v : V // eQ.symm (Quotient.mk s v) = k} ≃ Fin (orbitCard (eQ k)) :=
    (Equiv.subtypeEquivRight fun v ↦ by
      rw [eQ.symm_apply_eq, ← hrep_eq]).trans
      ((cyclePowEquiv g (rep k)).symm.trans (finCongr (hlen_eq k)))
  let coord : V ≃ Σ k : Fin (Fintype.card Q), Fin (orbitCard (eQ k)) :=
    (Equiv.sigmaFiberEquiv fun v : V ↦ eQ.symm (Quotient.mk s v)).symm.trans
      (Equiv.sigmaCongrRight fiberEquiv)
  refine ⟨⟨Fintype.card Q, fun k ↦ orbitCard (eQ k), fun k ↦ horbit_pos (eQ k), hmono,
    coord, fun v ↦ ?_⟩⟩
  let k := eQ.symm (Quotient.mk s v)
  have hgv_k : eQ.symm (Quotient.mk s (g v)) = k := by
    dsimp [k]; congr 1
    exact Quotient.sound (s := s) ⟨(-1 : ℤ), by simp⟩
  have h1 : (coord v).1 = k := rfl
  have h2 : (coord (g v)).1 = k := hgv_k
  have hval : ∀ (k' : Fin (Fintype.card Q)) (w : V) (hw : eQ.symm (Quotient.mk s w) = k'),
      (coord w).2.1 =
        ((cyclePowEquiv g (rep k')).symm ⟨w, by rw [hrep_eq, ← hw, eQ.apply_symm_apply]⟩).1 := by
    intro k' w hw
    subst hw
    dsimp [coord, fiberEquiv, finCongr]
    rfl
  refine Sigma.ext (h2.trans h1.symm)
    ((Fin.heq_ext_iff (congrArg (fun idx ↦ orbitCard (eQ idx)) (h2.trans h1.symm))).mpr ?_)
  rw [hval k (g v) hgv_k, hval k v rfl, h1]
  dsimp only
  rw [← hlen_eq k]
  have hstep := cyclePowEquiv_symm_g g (rep k)
    ⟨v, by rw [hrep_eq, eQ.apply_symm_apply]⟩
  exact congrArg Fin.val hstep

end CycleExistence

/-- Vertex type of the gear graph `Q(g)` associated with a sorted cycle decomposition `d`. -/
def GearVertex {V : Type*} [Fintype V] {g : Equiv.Perm V} (_d : SortedCycleDecomp g) : Type _ :=
  V

instance instFintypeGearVertex {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) : Fintype (GearVertex d) :=
  inferInstanceAs (Fintype V)

instance instDecidableEqGearVertex {V : Type*} [Fintype V] [DecidableEq V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) : DecidableEq (GearVertex d) :=
  inferInstanceAs (DecidableEq V)

/-- Directed edge relation of the gear graph `Q(g)`: intra-cycle edges along each directed
cycle `C^{[k]}` together with cross-cycle edges `g^{(k)}_u → g^{(k')}_v` whenever `k < k'`,
`gcd(ℓ_k, ℓ_{k'}) ≠ 1`, and `u ≡ v [MOD gcd(ℓ_k, ℓ_{k'})]`. -/
def GearEdge {V : Type*} [Fintype V] {g : Equiv.Perm V} (d : SortedCycleDecomp g)
    (u w : GearVertex d) : Prop :=
  (cyc d u = cyc d w ∧ (pos d u + 1) % cycLen d u = pos d w) ∨
  (cyc d u < cyc d w ∧ Nat.gcd (cycLen d u) (cycLen d w) ≠ 1 ∧
    pos d u ≡ pos d w [MOD Nat.gcd (cycLen d u) (cycLen d w)])

instance instDecidableRelGearEdge {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) : DecidableRel (GearEdge d) := fun u w ↦ by
  unfold GearEdge
  infer_instance

private instance instDecidableGearEdgeV {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) (u w : V) : Decidable (GearEdge d u w) :=
  instDecidableRelGearEdge d u w

/-- Quiver structure on `GearVertex d` with `PLift (GearEdge d u w)` as morphisms `u ⟶ w`. -/
instance instQuiverGearVertex {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) : Quiver (GearVertex d) where
  Hom u w := PLift (GearEdge d u w)

instance instFintypeGearHom {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) (u w : GearVertex d) : Fintype (u ⟶ w) :=
  Fintype.ofEquiv { _x : Unit // GearEdge d u w }
    { toFun := fun h ↦ ⟨h.2⟩
      invFun := fun h ↦ ⟨(), h.down⟩
      left_inv := fun ⟨(), _⟩ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl }

theorem card_gearHom_eq_iff {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) (u₁ w₁ u₂ w₂ : GearVertex d) :
    Fintype.card (u₁ ⟶ w₁) = Fintype.card (u₂ ⟶ w₂) ↔
      (GearEdge d u₁ w₁ ↔ GearEdge d u₂ w₂) := by
  have hle₁ : Fintype.card (u₁ ⟶ w₁) ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.mpr ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩
  have hle₂ : Fintype.card (u₂ ⟶ w₂) ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.mpr ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩
  have hpos₁ : 0 < Fintype.card (u₁ ⟶ w₁) ↔ GearEdge d u₁ w₁ :=
    Fintype.card_pos_iff.trans ⟨fun ⟨h⟩ ↦ h.down, fun h ↦ ⟨⟨h⟩⟩⟩
  have hpos₂ : 0 < Fintype.card (u₂ ⟶ w₂) ↔ GearEdge d u₂ w₂ :=
    Fintype.card_pos_iff.trans ⟨fun ⟨h⟩ ↦ h.down, fun h ↦ ⟨⟨h⟩⟩⟩
  by_cases h₁ : GearEdge d u₁ w₁ <;> by_cases h₂ : GearEdge d u₂ w₂
  · have hc₁ : Fintype.card (u₁ ⟶ w₁) = 1 := by have := hpos₁.mpr h₁; omega
    have hc₂ : Fintype.card (u₂ ⟶ w₂) = 1 := by have := hpos₂.mpr h₂; omega
    simp [h₁, h₂, hc₁, hc₂]
  · have hc₁ : Fintype.card (u₁ ⟶ w₁) = 1 := by have := hpos₁.mpr h₁; omega
    have hc₂ : Fintype.card (u₂ ⟶ w₂) = 0 := by
      by_contra hne; exact h₂ (hpos₂.mp (Nat.pos_of_ne_zero hne))
    simp [h₁, h₂, hc₁, hc₂]
  · have hc₁ : Fintype.card (u₁ ⟶ w₁) = 0 := by
      by_contra hne; exact h₁ (hpos₁.mp (Nat.pos_of_ne_zero hne))
    have hc₂ : Fintype.card (u₂ ⟶ w₂) = 1 := by have := hpos₂.mpr h₂; omega
    simp [h₁, h₂, hc₁, hc₂]
  · have hc₁ : Fintype.card (u₁ ⟶ w₁) = 0 := by
      by_contra hne; exact h₁ (hpos₁.mp (Nat.pos_of_ne_zero hne))
    have hc₂ : Fintype.card (u₂ ⟶ w₂) = 0 := by
      by_contra hne; exact h₂ (hpos₂.mp (Nat.pos_of_ne_zero hne))
    simp [h₁, h₂, hc₁, hc₂]

theorem mem_quiverAut₀_gearVertex_iff {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) (φ : Equiv.Perm (GearVertex d)) :
    φ ∈ QuiverAut₀ (GearVertex d) ↔ ∀ u w : V, GearEdge d u w ↔ GearEdge d (φ u) (φ w) := by
  rw [mem_quiverAut₀_iff_card]
  exact forall₂_congr fun u w ↦ card_gearHom_eq_iff d u w (φ u) (φ w)

end GearGraphDef

/-! ### 4. Cyclic containment `⟨g⟩ ≤ Aut₀(Q(g))` and structural edge lemmas -/

section GearContainment

theorem gearEdge_g_iff {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) (u w : V) :
    GearEdge d (g u) (g w) ↔ GearEdge d u w := by
  simp only [GearEdge, cyc_g, cycLen, pos_g]
  refine or_congr ?_ ?_
  · refine and_congr_right fun hc ↦ ?_
    rw [hc]
    constructor
    · intro h
      have hmod : (pos d u + 1) + 1 ≡ pos d w + 1 [MOD d.len (cyc d w)] := by
        calc (pos d u + 1) + 1 ≡ (pos d u + 1) % d.len (cyc d w) + 1 [MOD d.len (cyc d w)] :=
              (Nat.mod_modEq _ _).symm.add_right 1
          _ ≡ ((pos d u + 1) % d.len (cyc d w) + 1) % d.len (cyc d w) [MOD d.len (cyc d w)] :=
              (Nat.mod_modEq _ _).symm
          _ = (pos d w + 1) % d.len (cyc d w) := h
          _ ≡ pos d w + 1 [MOD d.len (cyc d w)] := Nat.mod_modEq _ _
      have hcancel : pos d u + 1 ≡ pos d w [MOD d.len (cyc d w)] :=
        Nat.ModEq.add_right_cancel' 1 hmod
      dsimp only [Nat.ModEq] at hcancel
      have hw_lt : pos d w < d.len (cyc d w) := pos_lt d w
      rw [Nat.mod_eq_of_lt hw_lt] at hcancel
      exact hcancel
    · intro h; rw [h]
  · refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    let G := Nat.gcd (d.len (cyc d u)) (d.len (cyc d w))
    have hG₁ : G ∣ d.len (cyc d u) := Nat.gcd_dvd_left _ _
    have hG₂ : G ∣ d.len (cyc d w) := Nat.gcd_dvd_right _ _
    have hu : (pos d u + 1) % d.len (cyc d u) ≡ pos d u + 1 [MOD G] :=
      (Nat.mod_modEq _ _).of_dvd hG₁
    have hw : (pos d w + 1) % d.len (cyc d w) ≡ pos d w + 1 [MOD G] :=
      (Nat.mod_modEq _ _).of_dvd hG₂
    constructor
    · intro h
      have h1 : pos d u + 1 ≡ pos d w + 1 [MOD G] := hu.symm.trans (h.trans hw)
      exact Nat.ModEq.add_right_cancel' 1 h1
    · intro h
      exact hu.trans ((h.add_right 1).trans hw.symm)

/-- Cast a vertex permutation on `V` to a permutation on `GearVertex d`. -/
def permToGear {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (_d : SortedCycleDecomp g) (φ : Equiv.Perm V) : Equiv.Perm (GearVertex _d) :=
  φ

/-- For every permutation `g` and every sorted cycle decomposition `d`, the cyclic group `⟨g⟩`
embeds in the vertex automorphism group `Aut₀(Q(g))`. -/
theorem zpowers_le_quiverAut₀_gearQuiver {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) :
    Subgroup.zpowers g ≤ QuiverAut₀ (GearVertex d) := by
  have hmem_g : permToGear d g ∈ QuiverAut₀ (GearVertex d) := by
    rw [mem_quiverAut₀_gearVertex_iff]
    intro u w
    exact (gearEdge_g_iff d u w).symm
  rintro _ ⟨k, rfl⟩
  exact Subgroup.zpow_mem (QuiverAut₀ (GearVertex d)) hmem_g k

theorem gearEdge_cyc_le {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) {u w : V} (h : GearEdge d u w) : cyc d u ≤ cyc d w := by
  rcases h with ⟨hc, _⟩ | ⟨hlt, _, _⟩
  · exact le_of_eq hc
  · exact le_of_lt hlt

theorem gearEdge_out_of_cycLen_one {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) {u : V} (hu : cycLen d u = 1) (y : V) :
    GearEdge d u y ↔ y = u := by
  have hpu : pos d u = 0 := by have := pos_lt d u; omega
  constructor
  · rintro (⟨hc, _⟩ | ⟨_, hgcd, _⟩)
    · apply eq_of_cyc_pos d hc.symm
      have := pos_lt d y
      dsimp only [cycLen] at hu this
      rw [← hc, hu] at this
      omega
    · simp [hu] at hgcd
  · rintro rfl
    left
    refine ⟨rfl, ?_⟩
    dsimp only [cycLen] at hu ⊢
    rw [hu, hpu]

theorem gearEdge_in_of_cycLen_one {V : Type*} [Fintype V] {g : Equiv.Perm V}
    (d : SortedCycleDecomp g) {u : V} (hu : cycLen d u = 1) (x : V) :
    GearEdge d x u ↔ x = u := by
  have hpu : pos d u = 0 := by have := pos_lt d u; omega
  constructor
  · rintro (⟨hc, _⟩ | ⟨_, hgcd, _⟩)
    · apply eq_of_cyc_pos d hc
      have hlt := pos_lt d x
      dsimp only [cycLen] at hu hlt
      rw [hc, hu] at hlt
      omega
    · simp [hu] at hgcd
  · rintro rfl
    exact (gearEdge_out_of_cycLen_one d hu x).mpr rfl

end GearContainment

end Papers.arxiv_2205_04774
