module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Konan, "The arithmetical
   combinatorics of k,l-regular partitions", arXiv:2207.12366, https://arxiv.org/abs/2207.12366,
   DOI: https://doi.org/10.1016/j.disc.2022.113278. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12366.Basic
public import Papers.arxiv_2207_12366.OverpartitionBridge
public import Papers.arxiv_2207_12366.BivariateSeries

/-!
# Schur's Partition Identity Reformulated (Theorem 5.1)

Unconditional formalization of Section 5 (Schur theorem reformulated, lines 398–406) of Isaac
Konan, *The arithmetical combinatorics of $k,l$-regular partitions*, `arXiv:2207.12366`, under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2207_12366

open Nat (Partition)
open Nat.Partition
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Schur's Theorem Reformulated -/

/-- A partition `p` of `n` satisfies the reformulated Schur frequency conditions if for every
`i ≥ 1`, at most one part lies in `{i, i + 1, i + 2}` (counting multiplicity) and at most one part
lies in `{3i, 3i + 1, 3i + 2, 3i + 3}` (counting multiplicity). -/
@[expose]
def IsSchurPartition {n : ℕ} (p : Partition n) : Prop :=
  (∀ i ≥ 1, p.parts.count i + p.parts.count (i + 1) + p.parts.count (i + 2) ≤ 1) ∧
    (∀ i ≥ 1,
      p.parts.count (3 * i) + p.parts.count (3 * i + 1) +
        p.parts.count (3 * i + 2) + p.parts.count (3 * i + 3) ≤ 1)

/-- Definitional unfolding of `Papers.arxiv_2207_12366.IsSchurPartition`. -/
theorem isSchurPartition_def {n : ℕ} (p : Partition n) :
    IsSchurPartition p ↔
      (∀ i ≥ 1, p.parts.count i + p.parts.count (i + 1) + p.parts.count (i + 2) ≤ 1) ∧
        (∀ i ≥ 1,
          p.parts.count (3 * i) + p.parts.count (3 * i + 1) +
            p.parts.count (3 * i + 2) + p.parts.count (3 * i + 3) ≤ 1) := Iff.rfl

@[simp, grind =]
theorem isSchurPartition_iff {n : ℕ} {p : Partition n} :
    IsSchurPartition p ↔
      (∀ i ≥ 1, p.parts.count i + p.parts.count (i + 1) + p.parts.count (i + 2) ≤ 1) ∧
        (∀ i ≥ 1,
          p.parts.count (3 * i) + p.parts.count (3 * i + 1) +
            p.parts.count (3 * i + 2) + p.parts.count (3 * i + 3) ≤ 1) := Iff.rfl

/-- Computable decidability of `Papers.arxiv_2207_12366.IsSchurPartition`. -/
instance instDecidableIsSchurPartition {n : ℕ} (p : Partition n) :
    Decidable (IsSchurPartition p) := by
  have hc : ∀ i, n < i → p.parts.count i = 0 := fun i hi ↦
    Multiset.count_eq_zero_of_notMem fun hm ↦ Nat.not_le_of_gt hi (le_of_mem_parts hm)
  exact decidable_of_iff
    ((∀ i ∈ Finset.Icc 1 n,
        p.parts.count i + p.parts.count (i + 1) + p.parts.count (i + 2) ≤ 1) ∧
      (∀ i ∈ Finset.Icc 1 n,
        p.parts.count (3 * i) + p.parts.count (3 * i + 1) +
          p.parts.count (3 * i + 2) + p.parts.count (3 * i + 3) ≤ 1))
    (and_congr
      (forall_ge_one_iff_Icc fun i hi ↦ by
        simp [hc i hi, hc (i + 1) (by omega), hc (i + 2) (by omega)])
      (forall_ge_one_iff_Icc fun i hi ↦ by
        simp [hc (3 * i) (by omega), hc (3 * i + 1) (by omega),
          hc (3 * i + 2) (by omega), hc (3 * i + 3) (by omega)]))

/-- The `Finset` of partitions of `n` satisfying the reformulated Schur frequency conditions. -/
@[expose]
def schurPartitions (n : ℕ) : Finset (Partition n) := Finset.univ.filter IsSchurPartition

/-- Definitional unfolding of `Papers.arxiv_2207_12366.schurPartitions`. -/
theorem schurPartitions_def (n : ℕ) :
    schurPartitions n = Finset.univ.filter IsSchurPartition := rfl

@[simp, grind =]
theorem mem_schurPartitions {n : ℕ} {p : Partition n} :
    p ∈ schurPartitions n ↔ IsSchurPartition p := by simp [schurPartitions_def]

/-- Every Schur partition has distinct parts. -/
theorem schurPartitions_subset_distincts (n : ℕ) : schurPartitions n ⊆ distincts n := by
  intro p hp; obtain ⟨h1, _⟩ := mem_schurPartitions.mp hp
  simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and,
    Multiset.nodup_iff_count_le_one]
  intro i; cases i with
  | zero => rw [Multiset.count_eq_zero_of_notMem fun h0 ↦ Nat.lt_irrefl 0 (p.parts_pos h0)]; decide
  | succ k => have := h1 (k + 1) (Nat.succ_pos k); omega

/-- Pairwise difference-gap relation for Schur partitions: consecutive parts differ by at least
`3`, and by at least `4` when the smaller part is divisible by `3`. -/
@[expose]
def SchurGap (a b : ℕ) : Prop := a + 3 ≤ b ∧ (3 ∣ a → a + 4 ≤ b)

/-- Definitional unfolding of `Papers.arxiv_2207_12366.SchurGap`. -/
theorem schurGap_def (a b : ℕ) : SchurGap a b ↔ a + 3 ≤ b ∧ (3 ∣ a → a + 4 ≤ b) := Iff.rfl

@[simp, grind =]
theorem schurGap_iff {a b : ℕ} : SchurGap a b ↔ a + 3 ≤ b ∧ (3 ∣ a → a + 4 ≤ b) := Iff.rfl

/-- Characterization of `IsSchurPartition` via `SchurGap` on the sorted list of parts under
`distinctsEquivList`. -/
theorem isSchurPartition_iff_pairwise_distinctsEquivList {n : ℕ} {p : Partition n} :
    IsSchurPartition p ↔
      ∃ hp : p ∈ distincts n, ((distinctsEquivList n ⟨p, hp⟩).1).Pairwise SchurGap := by
  constructor
  · intro hpS
    have hdist : p ∈ distincts n :=
      schurPartitions_subset_distincts n (mem_schurPartitions.mpr hpS)
    obtain ⟨h1, h2⟩ := hpS
    refine ⟨hdist,
      pairwise_of_lt_rel (distinctsEquivList n ⟨p, hdist⟩).2.1 fun a ha b hb hab ↦ ?_⟩
    have hca := (count_eq_one_iff_mem_distinctsEquivList ⟨p, hdist⟩ a).mpr ha
    have hcb := (count_eq_one_iff_mem_distinctsEquivList ⟨p, hdist⟩ b).mpr hb
    have hapos : 1 ≤ a := (distinctsEquivList n ⟨p, hdist⟩).2.2.1 a ha
    have hgap3 : a + 3 ≤ b := by
      by_contra hlt3; have := h1 a hapos
      rcases (by omega : b = a + 1 ∨ b = a + 2) with rfl | rfl <;>
        [rw [hca, hcb] at this; rw [hca, hcb] at this] <;> omega
    refine ⟨hgap3, fun ⟨k, hk⟩ ↦ ?_⟩; subst hk; by_contra hlt4
    have hk1 : 1 ≤ k := by omega
    have hbeq : b = 3 * k + 3 := by omega
    dsimp only at hca hcb; rw [hbeq] at hcb; have := h2 k hk1; omega
  · rintro ⟨hdist, hpw⟩
    have hnd : p.parts.Nodup := by
      simpa only [distincts, Finset.mem_filter, Finset.mem_univ, true_and] using hdist
    have hle : ∀ k, p.parts.count k ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnd
    have hlt := (distinctsEquivList n ⟨p, hdist⟩).2.1
    have hpair : ∀ u v, u < v → p.parts.count u = 0 ∨ p.parts.count v = 0 ∨ SchurGap u v := by
      intro u v huv; by_cases hu : p.parts.count u = 0
      · exact Or.inl hu
      · by_cases hv : p.parts.count v = 0
        · exact Or.inr (Or.inl hv)
        · exact Or.inr (Or.inr (rel_of_mem_pw_lt (key := id) hlt hpw
            ((count_eq_one_iff_mem_distinctsEquivList ⟨p, hdist⟩ u).mp
              (Nat.le_antisymm (hle u) (Nat.pos_of_ne_zero hu)))
            ((count_eq_one_iff_mem_distinctsEquivList ⟨p, hdist⟩ v).mp
              (Nat.le_antisymm (hle v) (Nat.pos_of_ne_zero hv))) huv))
    refine ⟨fun i _ ↦ ?_, fun i _ ↦ ?_⟩
    · have hsum := sum_le1_of_pw_zero hle [i, i + 1, i + 2] (by simp) fun u hu v hv huv ↦ by
        rcases hpair u v huv with h0 | h0 | ⟨hg, _⟩
        · exact Or.inl h0
        · exact Or.inr h0
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv; omega
      simpa [Nat.add_assoc] using hsum
    · have hsum := sum_le1_of_pw_zero hle [3 * i, 3 * i + 1, 3 * i + 2, 3 * i + 3] (by simp)
        fun u hu v hv huv ↦ by
          rcases hpair u v huv with h0 | h0 | ⟨hg3, hg4⟩
          · exact Or.inl h0
          · exact Or.inr h0
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
            rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> [
              omega; omega; omega; (have := hg4 ⟨i, rfl⟩; omega);
              omega; omega; omega; omega;
              omega; omega; omega; omega;
              omega; omega; omega; omega]
      simpa [Nat.add_assoc] using hsum

private def schurBlockSet (W u : ℕ) : Finset (List ℕ) :=
  (if 3 ∣ u then Finset.range 2 else Finset.range (W + 1)).image fun c ↦ List.replicate c u

private theorem mem_schurBlockSet {W u : ℕ} (hW : 1 ≤ W) {bk : List ℕ} :
    bk ∈ schurBlockSet W u ↔
      (∀ x ∈ bk, x = u ∧ True) ∧ bk.Pairwise (GenShift id (3 ∣ ·)) ∧
      bk.count u ≤ W ∧ (∀ b, (none : Option ℕ) = some b → ∀ t, bk ≠ b :: t) := by
  simp only [schurBlockSet, Finset.mem_image, and_true]; constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun x hx ↦ List.eq_of_mem_replicate hx, ?_, ?_, fun _ hb ↦ by cases hb⟩
    · rw [List.pairwise_replicate]; by_cases h3 : 3 ∣ u
      · simp only [h3, ↓reduceIte, Finset.mem_range] at hc; exact Or.inl (by omega)
      · exact Or.inr ⟨le_rfl, fun hd ↦ absurd hd h3⟩
    · simp only [List.count_replicate_self]; by_cases h3 : 3 ∣ u
      · simp only [h3, ↓reduceIte, Finset.mem_range] at hc; omega
      · simp only [h3, ↓reduceIte, Finset.mem_range] at hc; exact Nat.lt_succ_iff.mp hc
  · rintro ⟨heq, hpw, hlen⟩; refine ⟨bk.length, ?_, (eq_rep_of_forall_eq heq).symm⟩
    have hcnt : bk.count u = bk.length := List.count_eq_length.mpr fun x hx ↦ (heq x hx).symm
    by_cases h3 : 3 ∣ u
    · simp only [h3, ↓reduceIte, Finset.mem_range]; by_contra hge2
      obtain ⟨k, hk⟩ : ∃ k, bk.length = k + 2 := ⟨bk.length - 2, by omega⟩
      have hrep := eq_rep_of_forall_eq heq
      rw [hk, List.replicate_succ, List.replicate_succ] at hrep
      rw [hrep, List.pairwise_cons] at hpw
      exact Nat.lt_irrefl u ((hpw.1 u List.mem_cons_self).2 h3)
    · simp only [h3, ↓reduceIte, Finset.mem_range]; omega

private theorem mem_schurShiftedFinset {W : ℕ} (hW : 1 ≤ W) (M : ℕ) {us : List ℕ} :
    us ∈ shiftedFinset (schurBlockSet W) M ↔
      us.Pairwise (GenShift id (3 ∣ ·)) ∧ (∀ u ∈ us, 1 ≤ u ∧ u ≤ M) ∧ ∀ u, us.count u ≤ W := by
  simpa using mem_shiftedFinset_gen id (GenShift id (3 ∣ ·))
    (fun _ _ h ↦ ⟨by omega, fun _ ↦ h⟩) (fun _ _ h ↦ h.1) (fun _ ↦ True) id (fun _ ↦ rfl)
    none (by simp) (schurBlockSet W) W (fun _ _ ↦ mem_schurBlockSet hW) M (ls := us)

private noncomputable def schurUnitFactor (u : ℕ) : QSeries⟦X⟧ :=
  if 3 ∣ u then linFac (qVar ^ u) else geomInv (qVar ^ u)

private theorem vb_biv_schurBlock {W u : ℕ} (hu : 1 ≤ u) :
    VanishesBelow W
      (bivSeries List.length List.sum (schurBlockSet W u) - schurUnitFactor u) := by
  have hbiv : bivSeries List.length List.sum (schurBlockSet W u) =
      bivSeries List.length (fun l : List ℕ ↦ u * l.length) (schurBlockSet W u) :=
    PowerSeries.ext fun _ ↦ Finset.sum_congr rfl fun l hl ↦ by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hl).1
      simp [List.sum_replicate, smul_eq_mul, mul_comm]
  rw [hbiv, schurBlockSet]; intro r; rw [map_sub]
  rw [coeff_bivSeries_image (fun c ↦ List.replicate c u) 0 u _ (fun _ ↦ by simp)
    (fun c ↦ by simp)]
  simp only [Nat.zero_le, Nat.sub_zero, true_and]; by_cases hrW : r ≤ W
  · by_cases h3 : 3 ∣ u
    · simp only [schurUnitFactor, h3, ↓reduceIte, Finset.mem_range, linFac_def, zVar_def]
      rcases r with _ | _ | r
      · simp only [Order.lt_two_iff, zero_le, ↓reduceIte, pow_zero, map_pow,
          PowerSeries.coeff_zero_eq_constantCoeff, map_add, PowerSeries.constantCoeff_one,
          map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, mul_zero,
          add_zero, sub_self]
        intro d _; rfl
      · simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
          Nat.one_ne_zero, ↓reduceIte, zero_add, mul_one, pow_one, show 1 < 2 by decide,
          sub_self]
        intro d _; simp
      · simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
          Nat.succ_ne_zero, ↓reduceIte, show r + 2 ≠ 1 by omega, mul_zero, add_zero,
          show ¬ r + 2 < 2 by omega, sub_self]
        intro d _; simp
    · simp only [schurUnitFactor, h3, ↓reduceIte, Finset.mem_range, coeff_geomInv]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega : r < W + 1) hnot, ← pow_mul,
        mul_comm u r, sub_self]
      intro d _; simp
  · intro d hd
    have hW1 : 1 ≤ W := by omega
    have hnot : r ∉ (if 3 ∣ u then Finset.range 2 else Finset.range (W + 1)) := by
      by_cases h3 : 3 ∣ u
      · simp only [h3, ↓reduceIte, Finset.mem_range]; omega
      · simp only [h3, ↓reduceIte, Finset.mem_range]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_sub, map_neg, neg_eq_zero]
    by_cases h3 : 3 ∣ u
    · simp only [schurUnitFactor, h3, ↓reduceIte, linFac_def, zVar_def]
      rcases r with _ | _ | r
      · exact absurd (Nat.zero_le W) hrW
      · simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
          Nat.one_ne_zero, ↓reduceIte, zero_add, mul_one]
        exact qValLe_qPow (by omega : W ≤ u) d hd
      · simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
          Nat.succ_ne_zero, ↓reduceIte, show r + 2 ≠ 1 by omega, mul_zero, add_zero, map_zero]
    · simp only [schurUnitFactor, h3, ↓reduceIte, coeff_geomInv, ← pow_mul]
      exact qValLe_qPow (by nlinarith) d hd

private noncomputable def schurFactor (A B : QSeries) (m : ℕ) : QSeries⟦X⟧ :=
  linFac (A * B * (qVar ^ 3) ^ m) * geomInv (A * (qVar ^ 3) ^ m) * geomInv (B * (qVar ^ 3) ^ m)

private theorem vb_schur {M : ℕ} {A B xm : QSeries}
    (h1 : qValLe M (A * B * xm)) (h2 : qValLe M (A * xm)) (h3 : qValLe M (B * xm)) :
    VanishesBelow M (linFac (A * B * xm) * geomInv (A * xm) * geomInv (B * xm) - 1) :=
  vb_mul_sub1 (vb_mul_sub1 (vb_lf h1) (vb_gi h2)) (vb_gi h3)

private theorem vb_schur_nat (A B : QSeries) (m : ℕ) : VanishesBelow m (schurFactor A B m - 1) :=
  let hxm := qValLe_pow_mul (c := 3) (m := m) (by decide)
  vb_schur (qValLe_mul_l _ hxm) (qValLe_mul_l _ hxm) (qValLe_mul_l _ hxm)

private noncomputable def F₂ (A B : QSeries) : QSeries⟦X⟧ := limProd (schurFactor A B)
private noncomputable def H₂ (A B : QSeries) : QSeries := evalTri 3 (F₂ A B)

private theorem F₂_split_B (A B : QSeries) :
    F₂ A B = limProd (fun m ↦ linFac (A * B * (qVar ^ 3) ^ m) * geomInv (A * (qVar ^ 3) ^ m)) *
      limProd (fun m ↦ geomInv (B * (qVar ^ 3) ^ m)) :=
  limProd_mul (fun m ↦ let hxm := qValLe_pow_mul (c := 3) (m := m) (by decide)
    vb_mul_sub1 (vb_lf (qValLe_mul_l _ hxm)) (vb_gi (qValLe_mul_l _ hxm)))
    (fun m ↦ vb_gi (qValLe_mul_l B (qValLe_pow_mul (c := 3) (m := m) (by decide))))

private theorem H₂_step_both (A B : QSeries) :
    H₂ A B = (1 + A) * (1 + B) * H₂ (A * qVar ^ 3) (B * qVar ^ 3) := by
  have hshift : ∀ X Y : QSeries,
      (1 - PowerSeries.C X * zVar) * F₂ X Y = linFac (X * Y) * F₂ (X * qVar ^ 3) Y := by
    intro X Y
    have hfA : ∀ m, VanishesBelow m
        (linFac (X * Y * (qVar ^ 3) ^ m) * geomInv (X * (qVar ^ 3) ^ m) - 1) := fun m ↦
      let hxm := qValLe_pow_mul (c := 3) (m := m) (by decide)
      vb_mul_sub1 (vb_lf (qValLe_mul_l _ hxm)) (vb_gi (qValLe_mul_l _ hxm))
    rw [F₂_split_B X Y, F₂_split_B (X * qVar ^ 3) Y, ← mul_assoc,
      one_sub_mul_limProd_cons (U := linFac (X * Y)) hfA
        (by simp [pow_zero]), mul_assoc,
      show (fun m ↦ linFac (X * Y * (qVar ^ 3) ^ (m + 1)) * geomInv (X * (qVar ^ 3) ^ (m + 1))) =
        fun m ↦ linFac (X * qVar ^ 3 * Y * (qVar ^ 3) ^ m) *
          geomInv (X * qVar ^ 3 * (qVar ^ 3) ^ m) from funext fun m ↦ by
        rw [pow_succ']; ring_nf]
  have hres : ∀ X Y : QSeries,
      PowerSeries.rescale (qVar ^ 3) (F₂ X Y) =
        (1 - PowerSeries.C Y * zVar) * F₂ (X * qVar ^ 3) Y := by
    intro X Y
    have hfA : ∀ m, VanishesBelow m
        (linFac (X * qVar ^ 3 * Y * (qVar ^ 3) ^ m) *
          geomInv (X * qVar ^ 3 * (qVar ^ 3) ^ m) - 1) := fun m ↦
      let hxm := qValLe_pow_mul (c := 3) (m := m) (by decide)
      vb_mul_sub1 (vb_lf (qValLe_mul_l _ hxm)) (vb_gi (qValLe_mul_l _ hxm))
    have hfB : ∀ m, VanishesBelow m (geomInv (Y * (qVar ^ 3) ^ m) - 1) :=
      fun m ↦ vb_gi (qValLe_mul_l Y (qValLe_pow_mul (c := 3) (m := m) (by decide)))
    rw [F₂_split_B (X * qVar ^ 3) Y, mul_left_comm,
      one_sub_mul_limProd_cons (U := 1) hfB (by simp)]
    dsimp only [F₂]
    rw [rescale_limProd (qVar ^ 3) (vb_schur_nat X Y),
      show (fun m ↦ PowerSeries.rescale (qVar ^ 3) (schurFactor X Y m)) =
        fun m ↦ (linFac (X * qVar ^ 3 * Y * (qVar ^ 3) ^ m) *
          geomInv (X * qVar ^ 3 * (qVar ^ 3) ^ m)) * geomInv (Y * (qVar ^ 3) ^ (m + 1)) from
        funext fun m ↦ by
          dsimp only [schurFactor]
          simp only [map_mul, rescale_linFac, rescale_geomInv, pow_succ']; ring_nf,
      limProd_mul hfA fun m r d hd ↦ hfB (m + 1) r d (Nat.lt_succ_of_lt hd), one_mul]
  have hA : ∀ X Y : QSeries, H₂ X Y = (1 + X) * H₂ (X * qVar ^ 3) Y := fun X Y ↦ by
    refine evalTri_step_of_telescope (by decide) (1 + X) (T := -PowerSeries.C X * F₂ X Y) ?_
    have hresT : PowerSeries.rescale (qVar ^ 3) (-PowerSeries.C X * F₂ X Y) =
        -PowerSeries.C X * PowerSeries.rescale (qVar ^ 3) (F₂ X Y) := by
      rw [neg_mul, map_neg, map_mul, rescale_C, neg_mul]
    have hrew : (F₂ X Y - PowerSeries.C (1 + X) * F₂ (X * qVar ^ 3) Y) -
        (PowerSeries.rescale (qVar ^ 3) (-PowerSeries.C X * F₂ X Y) -
          zVar * (-PowerSeries.C X * F₂ X Y)) =
        ((1 - PowerSeries.C X * zVar) * F₂ X Y - linFac (X * Y) * F₂ (X * qVar ^ 3) Y) +
          PowerSeries.C X * (PowerSeries.rescale (qVar ^ 3) (F₂ X Y) -
            (1 - PowerSeries.C Y * zVar) * F₂ (X * qVar ^ 3) Y) := by
      rw [hresT, linFac_def, map_add, map_one, map_mul]; ring
    rw [hshift X Y, hres X Y, sub_self, sub_self, mul_zero, add_zero] at hrew
    exact sub_eq_zero.mp hrew
  have hcomm : ∀ X Y : QSeries, H₂ X Y = H₂ Y X := fun X Y ↦ by
    dsimp only [H₂, F₂]; refine congrArg (evalTri 3 ∘ limProd) (funext fun m ↦ ?_)
    dsimp only [schurFactor]; rw [show X * Y * (qVar ^ 3) ^ m = Y * X * (qVar ^ 3) ^ m by ring]
    ring
  rw [hA A B, hcomm (A * qVar ^ 3) B, hA B _, hcomm (B * qVar ^ 3) (A * qVar ^ 3), mul_assoc]

private theorem coeff_H₂_eq_regularPartitions (n : ℕ) :
    (H₂ qVar (qVar ^ 2)).coeff n = ((regularPartitions n 3 2).card : ℤ) := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (coeff_reg_eventually 3 n)
  let M := max (n + 1) (N₀ + 1)
  have hM1 : n + 1 ≤ M := le_max_left _ _
  have hM2 : N₀ ≤ 3 * M := by have := le_max_right (n + 1) (N₀ + 1); omega
  have htail : qValLe (n + 1) (H₂ (qVar ^ (3 * M + 1)) (qVar ^ (3 * M + 2)) - 1) := by
    rw [show H₂ (qVar ^ (3 * M + 1)) (qVar ^ (3 * M + 2)) - 1 =
      evalTri 3 (F₂ (qVar ^ (3 * M + 1)) (qVar ^ (3 * M + 2)) - 1) by
      dsimp only [H₂]; rw [evalTri_sub, evalTri_one]]
    exact qValLe_evalTri 3 (n + 1) (vb_limProd_sub1 (vb_schur_nat _ _) fun m ↦
      vb_schur (qValLe_mul_r (qValLe_mul_r (qValLe_qPow (by omega)) _) _)
        (qValLe_mul_r (qValLe_qPow (by omega)) _) (qValLe_mul_r (qValLe_qPow (by omega)) _))
  have hcoeff := coeff_iter_reg
    (fun k ↦ H₂ (qVar ^ (3 * k + 1)) (qVar ^ (3 * k + 2)))
    (fun k ↦ ∏ m ∈ Finset.range 2, (1 + qVar ^ (3 * k + (m + 1)))) 1 n M
    (fun k ↦ by
      rw [H₂_step_both, Finset.prod_range_succ, Finset.prod_range_one,
        show qVar ^ (3 * k + 1) * qVar ^ 3 = qVar ^ (3 * (k + 1) + 1) by
          rw [← pow_add]; exact congrArg (qVar ^ ·) (by ring),
        show qVar ^ (3 * k + 2) * qVar ^ 3 = qVar ^ (3 * (k + 1) + 2) by
          rw [← pow_add]; exact congrArg (qVar ^ ·) (by ring)]) htail
  simp only [mul_zero, zero_add, pow_one, mul_one] at hcoeff
  rw [hcoeff, prod_regular_mod (c := 3) (by decide) M, hN₀ (3 * M) hM2,
    coeff_regularPartitionsSeries]

private theorem card_schurShifted_eq_schurPartitions (n : ℕ) :
    ((shiftedFinset (schurBlockSet (n + 1)) (3 * (n + 1))).filter
      fun us ↦ 3 * tri us.length + us.sum = n).card = (schurPartitions n).card := by
  have hvs : ∀ d y : ℕ, d ≤ y → (fun d u : ℕ ↦ u - d) d y = y - d := fun _ _ _ ↦ rfl
  have has : ∀ d y : ℕ, d ≤ y → (fun d u : ℕ ↦ u + d) d (y - d) = y :=
    fun _ _ h ↦ Nat.sub_add_cancel h
  have hsts : ∀ d y : ℕ, 3 ∣ d → d + 1 ≤ y → (3 ∣ y - d ↔ 3 ∣ y) := fun d y hd hge ↦ by
    rw [← Nat.dvd_add_left hd, Nat.sub_add_cancel (by omega)]
  let e1 :
      {us // us ∈ (shiftedFinset (schurBlockSet (n + 1)) (3 * (n + 1))).filter
        fun us ↦ 3 * tri us.length + us.sum = n} ≃
      {l : List ℕ // l.Pairwise (· < ·) ∧ (∀ a ∈ l, 0 < a) ∧ l.sum = n ∧ l.Pairwise SchurGap} :=
    { toFun := fun ⟨us, hus⟩ ↦ by
        obtain ⟨hmem, hwt⟩ := Finset.mem_filter.mp hus
        obtain ⟨hpw, hbnd, _⟩ := (mem_schurShiftedFinset (by omega) _).mp hmem
        have hpos : ∀ u ∈ us, 1 ≤ u := fun u hu ↦ (hbnd u hu).1
        have hgap : (shiftAdd (fun d u ↦ u + d) 3 0 us).Pairwise SchurGap :=
          shiftAdd_pw (fun _ _ ↦ rfl) (fun d x hd ↦ Nat.dvd_add_left hd) (dvd_zero 3) hpw
        have hsum := sum_shiftAdd (c := 3) (val := id) (addO := fun d u ↦ u + d)
          (fun _ _ ↦ rfl) 0 us
        simp only [List.map_id, mul_zero, add_zero] at hsum
        exact ⟨shiftAdd (fun d u ↦ u + d) 3 0 us, hgap.imp fun h ↦ by have := h.1; omega,
          fun a ha ↦ by have := shiftAdd_ge (c := 3) (fun _ _ ↦ rfl) 0 us hpos a ha; omega,
          by omega, hgap⟩
      invFun := fun ⟨l, _, hpos, hsum, hpw⟩ ↦ by
        obtain ⟨hpw', hpos'', hinv⟩ :=
          shiftSub_pw (c := 3) (by decide) (P := fun _ ↦ True)
            (addO := fun d u ↦ u + d) (subO := fun d u ↦ u - d) hvs has hsts
            (fun _ _ _ _ ↦ Iff.rfl) (dvd_zero 3) hpw (fun a ha ↦ ⟨hpos a ha, trivial⟩)
        have hsum' : (shiftSub (fun d a ↦ a - d) 3 0 l).sum +
            3 * tri (shiftSub (fun d a ↦ a - d) 3 0 l).length = n := by
          have h1 := congrArg List.sum hinv
          have h2 := sum_shiftAdd (c := 3) (val := id) (addO := fun d u ↦ u + d)
            (fun _ _ ↦ rfl) 0 (shiftSub (fun d a ↦ a - d) 3 0 l)
          simp only [List.map_id, mul_zero, add_zero] at h2; rw [← h2, h1, hsum]
        have hlen := length_le_of_tri_sum (c := 3) (n := n) (by decide) id
          (fun x hx ↦ (hpos'' x hx).1) (by simpa using hsum')
        exact ⟨shiftSub (fun d a ↦ a - d) 3 0 l, Finset.mem_filter.mpr
          ⟨(mem_schurShiftedFinset (W := n + 1) (by omega) _).mpr ⟨hpw',
            fun u hu ↦ ⟨(hpos'' u hu).1, by
              have := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) u hu; omega⟩,
            fun u ↦ List.count_le_length.trans (by omega)⟩, by omega⟩⟩
      left_inv := fun ⟨us, _⟩ ↦
        Subtype.ext (shiftSub_shiftAdd (fun _ _ ↦ Nat.add_sub_cancel _ _) 0 us)
      right_inv := fun ⟨l, _, hpos, _, hpw⟩ ↦ Subtype.ext
        ((shiftSub_pw (c := 3) (by decide) (P := fun _ ↦ True)
          (addO := fun d u ↦ u + d) (subO := fun d u ↦ u - d) hvs has hsts
          (fun _ _ _ _ ↦ Iff.rfl) (dvd_zero 3) hpw (fun a ha ↦ ⟨hpos a ha, trivial⟩)).2.2) }
  let e2 :
      {l : List ℕ // l.Pairwise (· < ·) ∧ (∀ a ∈ l, 0 < a) ∧ l.sum = n ∧ l.Pairwise SchurGap} ≃
      {p // p ∈ schurPartitions n} :=
    { toFun := fun ⟨l, hlt, hpos, hsum, hpw⟩ ↦
        let pSub := (distinctsEquivList n).symm ⟨l, hlt, hpos, hsum⟩
        ⟨pSub.1, mem_schurPartitions.mpr (isSchurPartition_iff_pairwise_distinctsEquivList.mpr
          ⟨pSub.2, by simpa [pSub] using hpw⟩)⟩
      invFun := fun ⟨p, hp⟩ ↦
        let l := distinctsEquivList n ⟨p, schurPartitions_subset_distincts n hp⟩
        ⟨l.1, l.2.1, l.2.2.1, l.2.2.2,
          (isSchurPartition_iff_pairwise_distinctsEquivList.mp (mem_schurPartitions.mp hp)).2⟩
      left_inv := fun ⟨l, hlt, hpos, hsum, _⟩ ↦ Subtype.ext <| by
        change ((distinctsEquivList n) ((distinctsEquivList n).symm ⟨l, hlt, hpos, hsum⟩)).1 = l
        exact congrArg Subtype.val ((distinctsEquivList n).right_inv ⟨l, hlt, hpos, hsum⟩)
      right_inv := fun ⟨p, hp⟩ ↦ Subtype.ext <| by
        change ((distinctsEquivList n).symm
          (distinctsEquivList n ⟨p, schurPartitions_subset_distincts n hp⟩)).1 = p
        exact congrArg Subtype.val
          ((distinctsEquivList n).left_inv ⟨p, schurPartitions_subset_distincts n hp⟩) }
  rw [← Fintype.card_coe, ← Fintype.card_coe]; exact Fintype.card_congr (e1.trans e2)

private theorem coeff_H₂_eq_schurPartitions (n : ℕ) :
    (H₂ qVar (qVar ^ 2)).coeff n = ((schurPartitions n).card : ℤ) := by
  let K := n + 1
  let B := bivSeries List.length List.sum (shiftedFinset (schurBlockSet K) (3 * K))
  let Q := ∏ j ∈ Finset.range K, schurFactor qVar (qVar ^ 2) j
  have h1 : VanishesBelow K (B - Q) := by
    dsimp only [B, Q]
    rw [bivSeries_shiftedFinset id List.sum rfl (fun _ _ ↦ List.sum_append) _
      (fun M l hl x hx ↦ ((mem_schurShiftedFinset (by omega) M).mp hl).2.1 x hx |>.2)
      (fun M b hb x hx ↦ ((mem_schurBlockSet (by omega)).mp hb).1 x hx |>.1) (3 * K)]
    have hgroup : ∀ R : ℕ, ∏ m ∈ Finset.range (3 * R), schurUnitFactor (m + 1) =
        ∏ j ∈ Finset.range R, schurFactor qVar (qVar ^ 2) j := fun R ↦ by
      induction R with
      | zero => simp
      | succ R ih =>
        rw [show 3 * (R + 1) = 3 * R + 3 by ring, Finset.prod_range_add, ih,
          Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
        have h1 : ¬ 3 ∣ (3 * R + 0 + 1) := by omega
        have h2 : ¬ 3 ∣ (3 * R + 1 + 1) := by omega
        have h3 : 3 ∣ (3 * R + 2 + 1) := ⟨R + 1, by ring⟩
        simp only [schurUnitFactor, h1, h2, h3, ↓reduceIte, add_zero, schurFactor,
          show qVar ^ (3 * R + 1) = qVar * (qVar ^ 3) ^ R by
            rw [← pow_mul, add_comm, pow_add, pow_one, mul_comm 3 R],
          show qVar ^ (3 * R + 2) = qVar ^ 2 * (qVar ^ 3) ^ R by
            rw [← pow_mul, add_comm, pow_add, mul_comm 3 R],
          show qVar ^ (3 * R + 2 + 1) = qVar * qVar ^ 2 * (qVar ^ 3) ^ R by
            rw [← pow_mul, show 3 * R + 2 + 1 = 3 * R + 3 by ring, add_comm, pow_add,
              mul_comm 3 R]; ring]
        rw [Finset.prod_range_succ]
        set F0 := linFac (qVar * qVar ^ 2 * (qVar ^ 3) ^ R)
        set G1 := geomInv (qVar * (qVar ^ 3) ^ R); set G2 := geomInv (qVar ^ 2 * (qVar ^ 3) ^ R)
        ring
    rw [← hgroup K]; exact vb_prod_sub (Finset.range (3 * K)) _ _ fun m _ ↦
      vb_biv_schurBlock (Nat.succ_pos m)
  have hvb : VanishesBelow K (B - F₂ qVar (qVar ^ 2)) := by
    rw [show B - F₂ qVar (qVar ^ 2) = (B - Q) - (F₂ qVar (qVar ^ 2) - Q) by ring]
    exact vb_sub h1 (vb_limProd_sub_prod (vb_schur_nat qVar (qVar ^ 2)) K)
  have hev := qValLe_evalTri 3 K hvb n (Nat.lt_succ_self n)
  rw [evalTri_sub, map_sub, sub_eq_zero] at hev; dsimp only [B] at hev
  rw [coeff_evalTri_bivSeries (by decide) List.length List.sum _ n,
    card_schurShifted_eq_schurPartitions n] at hev
  exact hev.symm

/-- Ordinary generating series `∑_{n ≥ 0} #(schurPartitions n) X^n` over a semiring `R`. -/
@[expose]
noncomputable def schurPartitionsSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((schurPartitions n).card : R)

/-- Definitional unfolding of `Papers.arxiv_2207_12366.schurPartitionsSeries`. -/
theorem schurPartitionsSeries_def (R : Type*) [Semiring R] :
    schurPartitionsSeries R = PowerSeries.mk fun n ↦ ((schurPartitions n).card : R) := rfl

@[simp, grind =]
theorem coeff_schurPartitionsSeries (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (schurPartitionsSeries R) = ((schurPartitions n).card : R) :=
  PowerSeries.coeff_mk _ _

/-- **Theorem 5.1 (Schur theorem reformulated)**: at every weight `n : ℕ`, the number of
`(3, 2)`-regular partitions of `n` equals the number of partitions of `n` satisfying the
reformulated Schur frequency inequalities. -/
theorem card_regularPartitions_three_two_eq_schur (n : ℕ) :
    (regularPartitions n 3 2).card = (schurPartitions n).card :=
  Int.ofNat.inj ((coeff_H₂_eq_regularPartitions n).symm.trans (coeff_H₂_eq_schurPartitions n))

/-- Generating-series equality `regularPartitionsSeries R 3 2 = schurPartitionsSeries R` for
Theorem 5.1 over any semiring `R`. -/
theorem regularPartitionsSeries_three_two_eq_schurPartitionsSeries (R : Type*) [Semiring R] :
    regularPartitionsSeries R 3 2 = schurPartitionsSeries R := by
  ext n; simp [card_regularPartitions_three_two_eq_schur n]


private instance instDecidableSchurGap (a b : ℕ) : Decidable (SchurGap a b) :=
  inferInstanceAs (Decidable (a + 3 ≤ b ∧ (3 ∣ a → a + 4 ≤ b)))


private theorem isSchurPartition_ofNatList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a)
    (hs : l.sum = n) (hlt : l.Pairwise (· < ·)) (hgap : l.Pairwise SchurGap) :
    IsSchurPartition (ofNatList n l hl hs) := by
  let lSub : {l : List ℕ // l.Pairwise (· < ·) ∧ (∀ a ∈ l, 0 < a) ∧ l.sum = n} := ⟨l, hlt, hl, hs⟩
  let pSub := (distinctsEquivList n).symm lSub
  have hpval : pSub.1 = ofNatList n l hl hs := rfl
  have hlval : (distinctsEquivList n pSub).1 = l :=
    congrArg Subtype.val ((distinctsEquivList n).right_inv lSub)
  rw [← hpval]
  exact isSchurPartition_iff_pairwise_distinctsEquivList.mpr ⟨pSub.2, hlval.symm ▸ hgap⟩


/-- Concrete non-vacuity witnesses for `IsSchurPartition` at `n = 4` (`[4]`, count `1`) and
`n = 6` (`[6]` and `[1, 5]`, count `2`), matching `#(regularPartitions 4 3 2) = 1` and
`#(regularPartitions 6 3 2) = 2`. -/
theorem schur_witness_four_six :
    IsSchurPartition (ofNatList 4 [4] (by decide) rfl) ∧
      (schurPartitions 4).card = 1 ∧
      IsSchurPartition (ofNatList 6 [6] (by decide) rfl) ∧
      IsSchurPartition (ofNatList 6 [1, 5] (by decide) rfl) ∧
      (schurPartitions 6).card = 2 := by
  refine ⟨isSchurPartition_ofNatList _ _ _ _ (by decide) (by decide), ?_,
    isSchurPartition_ofNatList _ _ _ _ (by decide) (by decide),
    isSchurPartition_ofNatList _ _ _ _ (by decide) (by decide), ?_⟩
  · rw [← card_regularPartitions_three_two_eq_schur 4, card_regularPartitions_two_eq_countP]
    decide
  · rw [← card_regularPartitions_three_two_eq_schur 6, card_regularPartitions_two_eq_countP]
    decide


end Papers.arxiv_2207_12366
