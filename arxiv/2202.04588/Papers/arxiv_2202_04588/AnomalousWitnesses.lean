module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anamari Nakić,
   "Super-regular Steiner 2-designs", arXiv:2202.04588, https://arxiv.org/abs/2202.04588.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04588.AnomalousDesigns
public import PaperLib.Combinatorics.BlockDesign.GroupRegularDesign
public import PaperLib.Combinatorics.BlockDesign.PartialSpreadDF

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Anomalous `2-(5^3, 5, 1)` and `2-(7^3, 7, 1)` Witnesses (`arXiv:2202.04588v2`, Section 6)

Formalizes Theorem 6.2 and Corollary 6.3 (`main.tex` L909–911) of Marco
Buratti and Anamari Nakić, *"Super-regular Steiner 2-designs"* (`arXiv:2202.04588v2`), constructing
explicit anomalous `2-(5^3, 5, 1)` and `2-(7^3, 7, 1)` designs and deducing anomalous
`2-(p^n, p, 1)` designs for `p ∈ {5, 7}` and all `n ≥ 3`, under standard Lean axioms.

## Main declarations

- `thm_anomalous_125_5_1`: existence of an anomalous `2-(5^3, 5, 1)` design.
- `thm_anomalous_343_7_1`: existence of an anomalous `2-(7^3, 7, 1)` design.
- `cor_anomalous_ge_three`: existence of anomalous `2-(p^n, p, 1)` designs for `p ∈ {5, 7}` and
  all `n ≥ 3`.

## Source correspondence

- `main.tex` (`arXiv:2202.04588v2`):
  - Section 6 (`L818-L915`): Theorem 6.2 and Corollary 6.3.

## Formalization Notes

None for Theorem 6.2 and Corollary 6.3.
-/

public section

namespace Papers.arxiv_2202_04588

section Section6Theorem62AndCorollary63

private def fstAxisSubgroup (p : ℕ) : AddSubgroup (Fin 3 → ZMod p) where
  carrier := {v | v 1 = 0 ∧ v 2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  neg_mem' ha := ⟨by simp [ha.1], by simp [ha.2]⟩

private lemma fstAxisSubgroup_uniform (p : ℕ) [NeZero p] :
    AddSubgroup.IsUniformPartialSpread ({fstAxisSubgroup p} : Finset _) p 1 := by
  rw [AddSubgroup.isUniformPartialSpread_iff]
  refine ⟨AddSubgroup.isPartialSpread_singleton _, Finset.card_singleton _, fun H hH ↦ ?_⟩
  rw [Finset.mem_singleton.mp hH]
  let e : fstAxisSubgroup p ≃ ZMod p :=
    ⟨fun v ↦ v.1 0, fun a ↦ ⟨![a, 0, 0], rfl, rfl⟩,
     fun ⟨v, hv1, hv2⟩ ↦ Subtype.ext <| funext fun i ↦ by fin_cases i <;> simp [hv1, hv2],
     fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

private lemma fstAxisSubgroup_sum_eq_zero (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    have _ : NeZero p := ⟨hp.ne_zero⟩
    ((by classical exact ∑ x : fstAxisSubgroup p, (x : Fin 3 → ZMod p)) : Fin 3 → ZMod p) = 0 := by
  classical
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (fstAxisSubgroup p)
  let e : ZMod p ≃ fstAxisSubgroup p :=
    ⟨fun a ↦ ⟨![a, 0, 0], rfl, rfl⟩, fun v ↦ v.1 0, fun _ ↦ rfl,
     fun ⟨v, hv1, hv2⟩ ↦ Subtype.ext <| funext fun i ↦ by fin_cases i <;> simp [hv1, hv2]⟩
  have hsum : (∑ x : fstAxisSubgroup p, (x : Fin 3 → ZMod p)) =
      ∑ a : ZMod p, (![a, 0, 0] : Fin 3 → ZMod p) :=
    (Fintype.sum_equiv e (fun a ↦ (![a, 0, 0] : Fin 3 → ZMod p))
      (fun x : fstAxisSubgroup p ↦ (x : Fin 3 → ZMod p)) fun _ ↦ rfl).symm
  have hz : ∑ a : ZMod p, (![a, 0, 0] : Fin 3 → ZMod p) = 0 := by
    ext i; rw [Finset.sum_apply, Pi.zero_apply]
    fin_cases i
    · exact FiniteField.sum_univ_eq_zero_of_two_lt_card (by simpa using hp2)
    · simp
    · simp
  convert hsum.trans hz

private def rawVecToZMod {p : ℕ} (t : Fin p × Fin p × Fin p) : Fin 3 → ZMod p :=
  ![(t.1 : ZMod p), (t.2.1 : ZMod p), (t.2.2 : ZMod p)]

private def rawTripleSub {p : ℕ} (a b : Fin p × Fin p × Fin p) : Fin p × Fin p × Fin p :=
  (⟨(a.1.1 + p - b.1.1) % p, Nat.mod_lt _ a.1.isLt.bot_lt⟩,
   ⟨(a.2.1.1 + p - b.2.1.1) % p, Nat.mod_lt _ a.1.isLt.bot_lt⟩,
   ⟨(a.2.2.1 + p - b.2.2.1) % p, Nat.mod_lt _ a.1.isLt.bot_lt⟩)

private lemma rawVecToZMod_sub {p : ℕ} (a b : Fin p × Fin p × Fin p) :
    rawVecToZMod a - rawVecToZMod b = rawVecToZMod (rawTripleSub a b) := by
  have hsub : ∀ x y : Fin p,
      ((x : ZMod p) - (y : ZMod p)) = (((⟨(x.1 + p - y.1) % p,
        Nat.mod_lt _ x.isLt.bot_lt⟩ : Fin p) : ℕ) : ZMod p) := fun x y ↦ by
    have hlt : y.1 < p := y.isLt
    have heq : (x.1 + p - y.1 : ℕ) + y.1 = x.1 + p := by omega
    refine (eq_sub_of_add_eq ?_).symm
    calc (((x.1 + p - y.1) % p : ℕ) : ZMod p) + (y : ZMod p)
        = (((x.1 + p - y.1 : ℕ) : ZMod p)) + ((y.1 : ℕ) : ZMod p) := by
          rw [ZMod.natCast_mod]
      _ = ((x.1 + p - y.1 + y.1 : ℕ) : ZMod p) := by push_cast; rfl
      _ = ((x.1 + p : ℕ) : ZMod p) := by rw [heq]
      _ = (x : ZMod p) := by push_cast; simp
  ext i; fin_cases i <;> simp [rawVecToZMod, rawTripleSub, hsub]

private lemma zmodVec_eq_rawVec {p : ℕ} [NeZero p] (v : Fin 3 → ZMod p) :
    rawVecToZMod (⟨(v 0).val, ZMod.val_lt (v 0)⟩,
      ⟨(v 1).val, ZMod.val_lt (v 1)⟩, ⟨(v 2).val, ZMod.val_lt (v 2)⟩) = v := by
  ext i; fin_cases i <;> simp [rawVecToZMod]

private lemma rawVecToZMod_inj {p : ℕ} :
    Function.Injective (rawVecToZMod (p := p)) := by
  intro a b h
  have h0 : a.1 = b.1 := Fin.ext <| by
    have hv := congrArg ZMod.val (congrFun h 0)
    simpa [rawVecToZMod, ZMod.val_natCast_of_lt a.1.isLt, ZMod.val_natCast_of_lt b.1.isLt] using hv
  have h1 : a.2.1 = b.2.1 := Fin.ext <| by
    have hv := congrArg ZMod.val (congrFun h 1)
    simpa [rawVecToZMod, ZMod.val_natCast_of_lt a.2.1.isLt,
      ZMod.val_natCast_of_lt b.2.1.isLt] using hv
  have h2 : a.2.2 = b.2.2 := Fin.ext <| by
    have hv := congrArg ZMod.val (congrFun h 2)
    simpa [rawVecToZMod, ZMod.val_natCast_of_lt a.2.2.isLt,
      ZMod.val_natCast_of_lt b.2.2.isLt] using hv
  exact Prod.ext h0 (Prod.ext h1 h2)

private lemma raw_partialSpreadDF_of_check {p s : ℕ} [NeZero p] (hp : p.Prime) (hp2 : 2 < p)
    (raw : Fin s → Fin p → Fin p × Fin p × Fin p)
    (hinj_blk : ∀ (i : Fin s) (j₁ j₂ : Fin p), j₁ ≠ j₂ → raw i j₁ ≠ raw i j₂)
    (hdiff_blocks : ∀ (i₁ i₂ : Fin s), i₁ ≠ i₂ →
      ∃ j₁ : Fin p, ∀ j₂ : Fin p, raw i₁ j₁ ≠ raw i₂ j₂)
    (hsum0 : ∀ i : Fin s,
      (∑ j : Fin p, (raw i j).1.1) % p = 0 ∧
      (∑ j : Fin p, (raw i j).2.1.1) % p = 0 ∧
      (∑ j : Fin p, (raw i j).2.2.1) % p = 0)
    (hcov : ∀ d : Fin p × Fin p × Fin p, d.2.1.1 ≠ 0 ∨ d.2.2.1 ≠ 0 →
      ∃ (i : Fin s) (j₁ j₂ : Fin p), j₁ ≠ j₂ ∧ rawTripleSub (raw i j₁) (raw i j₂) = d)
    (hcard_eq : s * (p * (p - 1)) = p ^ 3 - p) :
    let blk : Fin s → Finset (Fin 3 → ZMod p) := fun i ↦
      (Finset.univ : Finset (Fin p)).image fun j ↦ rawVecToZMod (raw i j)
    let ℱ : Finset (Finset (Fin 3 → ZMod p)) := (Finset.univ : Finset (Fin s)).image blk
    AddSubgroup.IsSimpleAdditivePartialSpreadDF ℱ {fstAxisSubgroup p} p 1 := by
  classical
  intro blk ℱ
  have hblk_elem_inj : ∀ i : Fin s,
      Function.Injective (fun j : Fin p ↦ rawVecToZMod (raw i j)) :=
    fun i j₁ j₂ h ↦ by_contra fun hne ↦ hinj_blk i j₁ j₂ hne (rawVecToZMod_inj h)
  have hblk_inj : Function.Injective blk := fun i₁ i₂ heq ↦ by_contra fun hne ↦ by
    obtain ⟨j₁, hj₁⟩ := hdiff_blocks i₁ i₂ hne
    have hx_mem : rawVecToZMod (raw i₁ j₁) ∈ blk i₂ :=
      heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j₁)
    rcases Finset.mem_image.mp hx_mem with ⟨j₂, _, hj₂⟩
    exact hj₁ j₂ (rawVecToZMod_inj hj₂.symm)
  have hval : ℱ.val = (Finset.univ : Finset (Fin s)).val.map blk := by
    rw [Finset.image_val, (Finset.univ.nodup.map hblk_inj).dedup]
  have hsum_blk : ∀ i : Fin s, ∑ x ∈ blk i, x = 0 := fun i ↦ by
    rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hblk_elem_inj i h)]
    obtain ⟨hs0, hs1, hs2⟩ := hsum0 i
    ext k; rw [Finset.sum_apply, Pi.zero_apply]; fin_cases k
    · simpa [rawVecToZMod, ← Nat.cast_sum] using (ZMod.natCast_eq_zero_iff _ p).mpr
        (Nat.dvd_of_mod_eq_zero hs0)
    · simpa [rawVecToZMod, ← Nat.cast_sum] using (ZMod.natCast_eq_zero_iff _ p).mpr
        (Nat.dvd_of_mod_eq_zero hs1)
    · simpa [rawVecToZMod, ← Nat.cast_sum] using (ZMod.natCast_eq_zero_iff _ p).mpr
        (Nat.dvd_of_mod_eq_zero hs2)
  have hcard_blk : ∀ i : Fin s, (blk i).card = p := fun i ↦ by
    rw [Finset.card_image_of_injective _ (hblk_elem_inj i), Finset.card_univ, Fintype.card_fin]
  let tgt : Finset (Fin 3 → ZMod p) := Finset.univ.filter fun g ↦ ∀ H ∈ ({fstAxisSubgroup p} :
    Finset _), g ∉ H
  have hmem_tgt : ∀ g : Fin 3 → ZMod p, g ∈ tgt ↔ g ∉ fstAxisSubgroup p := fun g ↦ by
    simp [tgt]
  have htgt_card : tgt.card = p ^ 3 - p := by
    have hcard_f : tgt.card = (Fintype.card (Fin 3 → ZMod p) - 1) - 1 * (p - 1) := by
      simpa [tgt] using (fstAxisSubgroup_uniform p).card_filter_forall_notMem Nat.one_pos
    rw [hcard_f, Fintype.card_fun, Fintype.card_fin, ZMod.card]; omega
  have hsub_mult : tgt.val ≤ ℱ.val.bind Finset.diffMultiset := by
    rw [Multiset.le_iff_count]
    intro g
    by_cases hg : g ∈ tgt
    · rw [Multiset.count_eq_one_of_mem tgt.nodup hg, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero,
        Multiset.count_pos]
      have hgH : g ∉ fstAxisSubgroup p := (hmem_tgt g).mp hg
      let d : Fin p × Fin p × Fin p :=
        (⟨(g 0).val, ZMod.val_lt (g 0)⟩, ⟨(g 1).val, ZMod.val_lt (g 1)⟩,
          ⟨(g 2).val, ZMod.val_lt (g 2)⟩)
      have hd_nz : d.2.1.1 ≠ 0 ∨ d.2.2.1 ≠ 0 := by
        by_contra h0; push Not at h0
        exact hgH ⟨(ZMod.val_eq_zero _).mp h0.1, (ZMod.val_eq_zero _).mp h0.2⟩
      obtain ⟨i, j₁, j₂, hjne, hsub_d⟩ := hcov d hd_nz
      have hbi : blk i ∈ ℱ.val := Finset.mem_val.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      refine Multiset.mem_bind.mpr ⟨blk i, hbi,
        Finset.mem_diffMultiset_iff.mpr ⟨rawVecToZMod (raw i j₁),
          Finset.mem_image_of_mem _ (Finset.mem_univ _), rawVecToZMod (raw i j₂),
          Finset.mem_image_of_mem _ (Finset.mem_univ _), fun h ↦ hjne (hblk_elem_inj i h), ?_⟩⟩
      rw [rawVecToZMod_sub, hsub_d, zmodVec_eq_rawVec]
    · rw [Multiset.count_eq_zero.mpr hg]; exact Nat.zero_le _
  have hcard_lhs : (ℱ.val.bind Finset.diffMultiset).card = tgt.val.card := by
    rw [hval, Multiset.bind_map, Multiset.card_bind]
    have hconst : ((Finset.univ : Finset (Fin s)).val.map
          (Multiset.card ∘ fun a ↦ (blk a).diffMultiset)) =
        (Finset.univ : Finset (Fin s)).val.map fun _ ↦ p * (p - 1) :=
      Multiset.map_congr rfl fun i _ ↦ by
        simp [Function.comp_apply, Finset.card_diffMultiset, hcard_blk i]
    rw [hconst, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, Finset.card_val,
      Finset.card_univ, Fintype.card_fin, hcard_eq, Finset.card_val, htgt_card]
  have hbind_eq : ℱ.val.bind Finset.diffMultiset = 1 • tgt.val := by
    rw [one_smul]; exact (Multiset.eq_of_le_of_card_le hsub_mult hcard_lhs.le).symm
  rw [AddSubgroup.isSimpleAdditivePartialSpreadDF_iff, AddSubgroup.isAdditivePartialSpreadDF_iff,
    AddSubgroup.isPartialSpreadDF_iff]
  refine ⟨⟨AddSubgroup.isPartialSpread_singleton _, Nat.zero_lt_one, fun B hB ↦ ?_,
      by convert hbind_eq⟩, fun B hB ↦ ?_, fun H hH ↦ ?_⟩
  · rcases Finset.mem_image.mp (Finset.mem_val.mp hB) with ⟨i, _, rfl⟩; exact hcard_blk i
  · rcases Finset.mem_image.mp (Finset.mem_val.mp hB) with ⟨i, _, rfl⟩; exact hsum_blk i
  · rw [Finset.mem_singleton.mp hH]; convert fstAxisSubgroup_sum_eq_zero p hp hp2

private lemma existsAnomalous_three_of_raw_witness {p s : ℕ} [NeZero p] [NeZero s]
    (hp : p.Prime) (hp2 : 2 < p) (raw : Fin s → Fin p → Fin p × Fin p × Fin p)
    (hinj_blk : ∀ (i : Fin s) (j₁ j₂ : Fin p), j₁ ≠ j₂ → raw i j₁ ≠ raw i j₂)
    (hdiff_blocks : ∀ (i₁ i₂ : Fin s), i₁ ≠ i₂ →
      ∃ j₁ : Fin p, ∀ j₂ : Fin p, raw i₁ j₁ ≠ raw i₂ j₂)
    (hsum0 : ∀ i : Fin s,
      (∑ j : Fin p, (raw i j).1.1) % p = 0 ∧ (∑ j : Fin p, (raw i j).2.1.1) % p = 0 ∧
      (∑ j : Fin p, (raw i j).2.2.1) % p = 0)
    (hcov : ∀ d : Fin p × Fin p × Fin p, d.2.1.1 ≠ 0 ∨ d.2.2.1 ≠ 0 →
      ∃ (i : Fin s) (j₁ j₂ : Fin p), j₁ ≠ j₂ ∧ rawTripleSub (raw i j₁) (raw i j₂) = d)
    (hcard_eq : s * (p * (p - 1)) = p ^ 3 - p)
    {iC iD iD' : Fin s} {gC gD gD' x₀ p₀ p₁ q d₂ d'₂ : Fin 3 → ZMod p}
    (hDD' : (Finset.univ.image fun j ↦ rawVecToZMod (raw iD j) + gD) ≠
      Finset.univ.image fun j ↦ rawVecToZMod (raw iD' j) + gD')
    (hDisjD : Disjoint (Finset.univ.image fun j ↦ rawVecToZMod (raw iD j) + gD)
      ((Finset.univ : Finset (ZMod p)).image fun t ↦ ![t, 0, 0]))
    (hDisjD' : Disjoint (Finset.univ.image fun j ↦ rawVecToZMod (raw iD' j) + gD')
      ((Finset.univ : Finset (ZMod p)).image fun t ↦ ![t, 0, 0]))
    (hx₀₀ : x₀ ∈ (Finset.univ : Finset (ZMod p)).image fun t ↦ ![t, 0, 0])
    (hx₀₁ : x₀ ∈ Finset.univ.image fun j ↦ rawVecToZMod (raw 0 j))
    (hp₀₀ : p₀ ∈ (Finset.univ : Finset (ZMod p)).image fun t ↦ ![t, 0, 0])
    (hp₀C : p₀ ∈ Finset.univ.image fun j ↦ rawVecToZMod (raw iC j) + gC) (hp₀_ne : p₀ ≠ x₀)
    (hp₁₁ : p₁ ∈ Finset.univ.image fun j ↦ rawVecToZMod (raw 0 j))
    (hp₁C : p₁ ∈ Finset.univ.image fun j ↦ rawVecToZMod (raw iC j) + gC)
    (hp₁_ne_x₀ : p₁ ≠ x₀) (hp₀₁ : p₀ ≠ p₁)
    (hq₁ : q ∈ Finset.univ.image fun j ↦ rawVecToZMod (raw 0 j))
    (hqD : q ∈ Finset.univ.image fun j ↦ rawVecToZMod (raw iD j) + gD)
    (hqD' : q ∈ Finset.univ.image fun j ↦ rawVecToZMod (raw iD' j) + gD')
    (hd₂ : d₂ ∈ ((Finset.univ : Finset (ZMod p)).image fun t ↦ ![t, 0, 0]) ∨
      d₂ ∈ (Finset.univ.image fun j ↦ rawVecToZMod (raw 0 j)) ∨
      d₂ ∈ Finset.univ.image fun j ↦ rawVecToZMod (raw iC j) + gC)
    (hd₂D : d₂ ∈ Finset.univ.image fun j ↦ rawVecToZMod (raw iD j) + gD) (hd₂_ne : d₂ ≠ q)
    (hd'₂ : d'₂ ∈ ((Finset.univ : Finset (ZMod p)).image fun t ↦ ![t, 0, 0]) ∨
      d'₂ ∈ (Finset.univ.image fun j ↦ rawVecToZMod (raw 0 j)) ∨
      d'₂ ∈ Finset.univ.image fun j ↦ rawVecToZMod (raw iC j) + gC)
    (hd'₂D' : d'₂ ∈ Finset.univ.image fun j ↦ rawVecToZMod (raw iD' j) + gD')
    (hd'₂_ne : d'₂ ≠ q) :
    ExistsAnomalousDesign p 3 := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  let blk : Fin s → Finset (Fin 3 → ZMod p) := fun i ↦
    (Finset.univ : Finset (Fin p)).image fun j ↦ rawVecToZMod (raw i j)
  let ℱ : Finset (Finset (Fin 3 → ZMod p)) := (Finset.univ : Finset (Fin s)).image blk
  have hℱ : AddSubgroup.IsSimpleAdditivePartialSpreadDF ℱ {fstAxisSubgroup p} p 1 :=
    raw_partialSpreadDF_of_check hp hp2 raw hinj_blk hdiff_blocks hsum0 hcov hcard_eq
  let ℬ := AddSubgroup.simplePartialSpreadDevelopment ℱ {fstAxisSubgroup p}
  have hk2 : 2 ≤ p := by omega
  have hbibd := hℱ.isSimplePartialSpreadDF.isBIBD_simplePartialSpreadDevelopment
    (fstAxisSubgroup_uniform p) hk2
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hbibd
  have hp_le_pow : p ≤ p ^ 3 := Nat.le_self_pow (by decide) p
  have hst : IsSteinerTwoDesign ℬ (Fintype.card (ZMod p) ^ 3) (Fintype.card (ZMod p)) := by
    rw [ZMod.card]; exact isSteinerTwoDesign_iff.mpr ⟨hk2, hp_le_pow, hbibd⟩
  have htor : ∀ g : Fin 3 → ZMod p, p • g = 0 := fun g ↦ by ext i; simp [nsmul_eq_mul]
  have hsup : ℬ.IsSuperRegular (Fin 3 → ZMod p) :=
    hℱ.isSuperRegular_simplePartialSpreadDevelopment (fstAxisSubgroup_uniform p) htor
  let B₀ : Finset (Fin 3 → ZMod p) := (Finset.univ : Finset (ZMod p)).image fun t ↦ ![t, 0, 0]
  have hB₀ : B₀ ∈ ℬ := AddSubgroup.mem_simplePartialSpreadDevelopment_iff.mpr
    (Or.inr ⟨fstAxisSubgroup p, Finset.mem_singleton_self _,
      AddSubgroup.mem_cosets_iff.mpr ⟨0, fun x ↦ by
        simp only [B₀, sub_zero, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ ⟨rfl, rfl⟩, fun ⟨hx1, hx2⟩ ↦ ⟨x 0, by
          ext i; fin_cases i <;> simp [hx1, hx2]⟩⟩⟩⟩)
  have hmem_dev : ∀ (i : Fin s) (g : Fin 3 → ZMod p), (blk i).image (· + g) ∈ ℬ := fun i g ↦
    AddSubgroup.mem_simplePartialSpreadDevelopment_iff.mpr
      (Or.inl ⟨blk i, Finset.mem_image_of_mem _ (Finset.mem_univ _), g, rfl⟩)
  have himg : ∀ (i : Fin s) (g : Fin 3 → ZMod p),
      (blk i).image (· + g) = Finset.univ.image fun j ↦ rawVecToZMod (raw i j) + g := fun i g ↦ by
    ext x
    simp only [blk, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨y, ⟨j, hj⟩, hyx⟩ ↦ ⟨j, by rw [hj, hyx]⟩,
      fun ⟨j, hjx⟩ ↦ ⟨rawVecToZMod (raw i j), ⟨j, rfl⟩, hjx⟩⟩
  have hB₁ : Finset.univ.image (fun j ↦ rawVecToZMod (raw 0 j)) ∈ ℬ := by
    simpa [blk] using hmem_dev 0 0
  have hC : (Finset.univ.image fun j ↦ rawVecToZMod (raw iC j) + gC) ∈ ℬ :=
    himg iC gC ▸ hmem_dev iC gC
  have hD : (Finset.univ.image fun j ↦ rawVecToZMod (raw iD j) + gD) ∈ ℬ :=
    himg iD gD ▸ hmem_dev iD gD
  have hD' : (Finset.univ.image fun j ↦ rawVecToZMod (raw iD' j) + gD') ∈ ℬ :=
    himg iD' gD' ▸ hmem_dev iD' gD'
  have hnot_iso := not_affineLines_iso_of_failed_parallel (F := ZMod p) hB₀ hB₁ hC hD hD'
    (by convert hDD') (by convert hDisjD) (by convert hDisjD')
    (by convert hx₀₀) (by convert hx₀₁) (by convert hp₀₀) (by convert hp₀C) hp₀_ne
    (by convert hp₁₁) (by convert hp₁C) hp₁_ne_x₀ hp₀₁
    (by convert hq₁) (by convert hqD) (by convert hqD')
    (by convert hd₂) (by convert hd₂D) hd₂_ne (by convert hd'₂) (by convert hd'₂D') hd'₂_ne
  exact existsAnomalousDesign_iff.mpr ⟨ZMod p, inferInstance, inferInstance, ℬ, ZMod.card p,
    isAnomalousDesign_iff.mpr ⟨hst, hsup, hnot_iso⟩⟩

private def blocks5Raw : Fin 6 → Fin 5 → Fin 5 × Fin 5 × Fin 5
  | 0, 0 => (0,0,0) | 0, 1 => (1,0,1) | 0, 2 => (1,0,4) | 0, 3 => (4,1,0) | 0, 4 => (4,4,0)
  | 1, 0 => (0,0,0) | 1, 1 => (1,4,3) | 1, 2 => (1,1,2) | 1, 3 => (4,4,2) | 1, 4 => (4,1,3)
  | 2, 0 => (0,0,0) | 2, 1 => (1,3,2) | 2, 2 => (1,2,3) | 2, 3 => (4,4,4) | 2, 4 => (4,1,1)
  | 3, 0 => (0,0,0) | 3, 1 => (1,0,2) | 3, 2 => (1,0,3) | 3, 3 => (4,2,0) | 3, 4 => (4,3,0)
  | 4, 0 => (0,0,0) | 4, 1 => (1,3,1) | 4, 2 => (1,2,4) | 4, 3 => (4,3,4) | 4, 4 => (4,2,1)
  | 5, 0 => (0,0,0) | 5, 1 => (1,1,4) | 5, 2 => (1,4,1) | 5, 3 => (4,3,3) | 5, 4 => (4,2,2)

private def blocks7Raw : Fin 8 → Fin 7 → Fin 7 × Fin 7 × Fin 7
  | 0,0 => (0,0,0) | 0,1 => (1,1,0) | 0,2 => (1,6,0) | 0,3 => (2,2,1) | 0,4 => (2,5,6)
  | 0,5 => (4,2,0) | 0,6 => (4,5,0) | 1,0 => (0,0,0) | 1,1 => (1,2,4) | 1,2 => (1,5,3)
  | 1,3 => (2,0,3) | 1,4 => (2,0,4) | 1,5 => (4,4,1) | 1,6 => (4,3,6) | 2,0 => (0,0,0)
  | 2,1 => (1,2,2) | 2,2 => (1,5,5) | 2,3 => (2,2,6) | 2,4 => (2,5,1) | 2,5 => (4,4,4)
  | 2,6 => (4,3,3) | 3,0 => (0,0,0) | 3,1 => (1,3,5) | 3,2 => (1,4,2) | 3,3 => (2,1,6)
  | 3,4 => (2,6,1) | 3,5 => (4,6,3) | 3,6 => (4,1,4) | 4,0 => (0,0,0) | 4,1 => (1,0,1)
  | 4,2 => (1,0,6) | 4,3 => (2,6,2) | 4,4 => (2,1,5) | 4,5 => (4,0,2) | 4,6 => (4,0,5)
  | 5,0 => (0,0,0) | 5,1 => (1,3,2) | 5,2 => (1,4,5) | 5,3 => (2,4,0) | 5,4 => (2,3,0)
  | 5,5 => (4,6,4) | 5,6 => (4,1,3) | 6,0 => (0,0,0) | 6,1 => (1,5,2) | 6,2 => (1,2,5)
  | 6,3 => (2,1,2) | 6,4 => (2,6,5) | 6,5 => (4,3,4) | 6,6 => (4,4,3) | 7,0 => (0,0,0)
  | 7,1 => (1,2,3) | 7,2 => (1,5,4) | 7,3 => (2,1,1) | 7,4 => (2,6,6) | 7,5 => (4,4,6)
  | 7,6 => (4,3,1)

private def inv5Row (d0 d1 : Fin 5) : ℕ :=
  match d0.1, d1.1 with
  | 0, 0 => 41549795400 | 0, 1 => 29260304198 | 0, 2 => 18672149719 | 0, 3 => 22510939823
  | 0, 4 => 75302401744
  | 1, 0 => 5351175750 | 1, 1 => 65907795454 | 1, 2 => 55892895529 | 1, 3 => 53086628328
  | 1, 4 => 27439422753
  | 2, 0 => 20130934950 | 2, 1 => 7554691459 | 2, 2 => 70671023888 | 2, 3 => 32192637484
  | 2, 4 => 6780016313
  | 3, 0 => 21150502050 | 3, 1 => 8594237667 | 3, 2 => 71690455096 | 3, 3 => 36269954592
  | 3, 4 => 10877448421
  | 4, 0 => 764482800 | 4, 1 => 64446220515 | 4, 2 => 51306655590 | 4, 3 => 58692435395
  | 4, 4 => 32998293920
  | _, _ => 0

private def inv5Code (d0 d1 d2 : Fin 5) : ℕ := (inv5Row d0 d1 / 150 ^ d2.1) % 150

private lemma inv5_slice_ok (d0 : Fin 5)
    (hok : ∀ d1 d2 : Fin 5, d1.1 ≠ 0 ∨ d2.1 ≠ 0 →
      let c := inv5Code d0 d1 d2
      let i : Fin 6 := ⟨(c / 25) % 6, Nat.mod_lt _ (by decide)⟩
      let j₁ : Fin 5 := ⟨(c / 5) % 5, Nat.mod_lt _ (by decide)⟩
      let j₂ : Fin 5 := ⟨c % 5, Nat.mod_lt _ (by decide)⟩
      j₁ ≠ j₂ ∧ rawTripleSub (blocks5Raw i j₁) (blocks5Raw i j₂) = (d0, d1, d2)) :
    ∀ d1 d2 : Fin 5, d1.1 ≠ 0 ∨ d2.1 ≠ 0 → ∃ (i : Fin 6) (j₁ j₂ : Fin 5),
      j₁ ≠ j₂ ∧ rawTripleSub (blocks5Raw i j₁) (blocks5Raw i j₂) = (d0, d1, d2) :=
  fun d1 d2 h ↦ ⟨_, _, _, hok d1 d2 h⟩

private def inv7Row (d0 d1 : Fin 7) : ℕ :=
  match d0.1, d1.1 with
  | 0, 0 => 305270722784832000 | 0, 1 => 1400672323854455870 | 0, 2 => 1197801460986957609
  | 0, 3 => 262469204052783247 | 0, 4 => 1443054278980023241 | 0, 5 => 773883438428594415
  | 0, 6 => 594909552446534276
  | 1, 0 => 862968840234961200 | 1, 1 => 928435860731688807 | 1, 2 => 728147376016831672
  | 1, 3 => 521778340904329516 | 1, 4 => 121440535833808724 | 1, 5 => 291972023280227678
  | 1, 6 => 126625729260087214
  | 2, 0 => 157616055709778400 | 2, 1 => 690425436274545834 | 2, 2 => 488823897205128788
  | 2, 3 => 188228716431335873 | 2, 4 => 1364861151422255866 | 2, 5 => 118174354647090782
  | 2, 6 => 1522919304802790242
  | 3, 0 => 985104373344412800 | 3, 1 => 1359732547214776436 | 3, 2 => 1158535320277513606
  | 3, 3 => 223065606637099237 | 3, 4 => 1432466041566582043 | 3, 5 => 779703993204915205
  | 3, 6 => 553847075452934844
  | 4, 0 => 854410637413046400 | 4, 1 => 1261183736778926820 | 4, 2 => 1059903229650944035
  | 4, 3 => 374454511402554013 | 4, 4 => 1550923106329473619 | 4, 5 => 681071491954345642
  | 4, 6 => 455298059705085212
  | 5, 0 => 141108534619850400 | 5, 1 => 620537128303819030 | 5, 2 => 419150833524481976
  | 5, 3 => 139035448460131048 | 5, 4 => 1315667883451051049 | 5, 5 => 15569450963880770
  | 5, 6 => 1420262996832060222
  | 6, 0 => 809597856553039200 | 6, 1 => 846474592760487202 | 6, 2 => 646094127696023660
  | 6, 3 => 472574832935524712 | 6, 4 => 72155107863723904 | 6, 5 => 275454569647426066
  | 6, 6 => 44664461288885601
  | _, _ => 0

private def inv7Code (d0 d1 d2 : Fin 7) : ℕ := (inv7Row d0 d1 / 400 ^ d2.1) % 400

private lemma inv7_slice_ok (d0 : Fin 7)
    (hok : ∀ d1 d2 : Fin 7, d1.1 ≠ 0 ∨ d2.1 ≠ 0 →
      let c := inv7Code d0 d1 d2
      let i : Fin 8 := ⟨(c / 49) % 8, Nat.mod_lt _ (by decide)⟩
      let j₁ : Fin 7 := ⟨(c / 7) % 7, Nat.mod_lt _ (by decide)⟩
      let j₂ : Fin 7 := ⟨c % 7, Nat.mod_lt _ (by decide)⟩
      j₁ ≠ j₂ ∧ rawTripleSub (blocks7Raw i j₁) (blocks7Raw i j₂) = (d0, d1, d2)) :
    ∀ d1 d2 : Fin 7, d1.1 ≠ 0 ∨ d2.1 ≠ 0 → ∃ (i : Fin 8) (j₁ j₂ : Fin 7),
      j₁ ≠ j₂ ∧ rawTripleSub (blocks7Raw i j₁) (blocks7Raw i j₂) = (d0, d1, d2) :=
  fun d1 d2 h ↦ ⟨_, _, _, hok d1 d2 h⟩

private lemma blocks5_cov : ∀ d : Fin 5 × Fin 5 × Fin 5, d.2.1.1 ≠ 0 ∨ d.2.2.1 ≠ 0 →
    ∃ (i : Fin 6) (j₁ j₂ : Fin 5), j₁ ≠ j₂ ∧
      rawTripleSub (blocks5Raw i j₁) (blocks5Raw i j₂) = d := by
  rintro ⟨d0, d1, d2⟩ h
  fin_cases d0 <;> exact inv5_slice_ok _ (by decide) d1 d2 h

private lemma blocks7_cov : ∀ d : Fin 7 × Fin 7 × Fin 7, d.2.1.1 ≠ 0 ∨ d.2.2.1 ≠ 0 →
    ∃ (i : Fin 8) (j₁ j₂ : Fin 7), j₁ ≠ j₂ ∧
      rawTripleSub (blocks7Raw i j₁) (blocks7Raw i j₂) = d := by
  rintro ⟨d0, d1, d2⟩ h
  fin_cases d0 <;> exact inv7_slice_ok _ (by decide) d1 d2 h

/-- **Theorem 6.2 (, `p = 5`)**: There exists an anomalous `2-(5^3, 5, 1)` design.
-/
theorem thm_anomalous_125_5_1 : ExistsAnomalousDesign 5 3 :=
  existsAnomalous_three_of_raw_witness (by decide) (by decide) blocks5Raw
    (by decide) (fun i₁ i₂ hne ↦ ⟨1, fun j₂ ↦ by revert i₁ i₂ j₂ hne; decide⟩)
    (by decide) blocks5_cov (by decide)
    (iC := 3) (iD := 0) (iD' := 5) (gC := ![0, 0, 3]) (gD := ![0, 0, 3]) (gD' := ![0, 4, 0])
    (x₀ := ![0, 0, 0]) (p₀ := ![1, 0, 0]) (p₁ := ![1, 0, 1]) (q := ![1, 0, 4])
    (d₂ := ![0, 0, 3]) (d'₂ := ![4, 2, 3])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (Or.inr (Or.inr (by decide))) (by decide) (by decide)
    (Or.inr (Or.inr (by decide))) (by decide) (by decide)

/-- **Theorem 6.2 (, `p = 7`)**: There exists an anomalous `2-(7^3, 7, 1)` design.
-/
theorem thm_anomalous_343_7_1 : ExistsAnomalousDesign 7 3 :=
  existsAnomalous_three_of_raw_witness (by decide) (by decide) blocks7Raw
    (by decide) (fun i₁ i₂ hne ↦ ⟨1, fun j₂ ↦ by revert i₁ i₂ j₂ hne; decide⟩)
    (by decide) blocks7_cov (by decide)
    (iC := 5) (iD := 7) (iD' := 6) (gC := ![6, 4, 0]) (gD := ![6, 5, 6]) (gD' := ![0, 1, 5])
    (x₀ := ![0, 0, 0]) (p₀ := ![1, 0, 0]) (p₁ := ![1, 1, 0]) (q := ![1, 6, 0])
    (d₂ := ![0, 0, 2]) (d'₂ := ![0, 1, 5])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (Or.inr (Or.inr (by decide))) (by decide) (by decide)
    (Or.inr (Or.inr (by decide))) (by decide) (by decide)

/-- **Corollary 6.3 (`main.tex` L909–911)**: There exists an anomalous `2-(p^n, p, 1)` design for
`p ∈ {5, 7}` and any integer `n ≥ 3`. -/
theorem cor_anomalous_ge_three :
    ∀ p ∈ ({5, 7} : Finset ℕ), ∀ n ≥ 3, ExistsAnomalousDesign p n := by
  intro p hp n hn
  rcases Finset.mem_insert.mp hp with rfl | hp7
  · exact cor_existsAnomalousDesign_ge thm_anomalous_125_5_1 n hn
  · rw [Finset.mem_singleton.mp hp7]
    exact cor_existsAnomalousDesign_ge thm_anomalous_343_7_1 n hn

end Section6Theorem62AndCorollary63

end Papers.arxiv_2202_04588
