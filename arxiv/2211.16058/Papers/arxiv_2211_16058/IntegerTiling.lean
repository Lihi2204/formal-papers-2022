module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Mordechai Etkind, Nir Lev, "Functions
   tiling simultaneously with two arithmetic progressions", arXiv:2211.16058,
   https://arxiv.org/abs/2211.16058, DOI: https://doi.org/10.1112/plms.12570. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DoublyStochasticArray
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2211_16058.Tiling

/-!
# Simultaneous Tiling by Integer Translates and Commensurate Real Progressions

Simultaneous translational tiling of `ℤ` along `nℤ` and `mℤ` and of `ℝ` along commensurate
arithmetic progressions for Etkind & Lev, *Functions tiling simultaneously with two arithmetic
progressions*. We establish automatic `ℓ¹(ℤ)` summability and level proportionality, prove the
sharp support-size lower bound `n + m - gcd(n, m)` via Chinese remainder reduction to complex
rectangular arrays with uniform marginals, construct explicit minimal-support integer and real
tiles supported on intervals of length `n + m - gcd(n, m)`, develop the real-to-integer coset
slice equivalence and Tonelli fiber-counting formula, and deduce the commensurate real-line
theorems together with rescaled rationally dependent corollaries.

## Main declarations

- Integer summability, level proportionality, and matrix support bound:
  `Papers.arxiv_2211_16058.propH2_1`, `Papers.arxiv_2211_16058.thmD1_1`.
- Sharp integer-tiling support lower bound & minimal-support construction:
  `Papers.arxiv_2211_16058.thmH3_1`, `Papers.arxiv_2211_16058.thmH3_1_ncard`,
  `Papers.arxiv_2211_16058.intBoxConv`, `Papers.arxiv_2211_16058.thmH3_2`,
  `Papers.arxiv_2211_16058.isLeast_encard_support_simultaneousIntTile`.
- Real-to-integer coset slicing & Tonelli fiber-counting identity:
  `Papers.arxiv_2211_16058.intSlice`, `Papers.arxiv_2211_16058.lemH1_1`,
  `Papers.arxiv_2211_16058.simultaneousTile_nat_iff_ae_simultaneousIntTile`,
  `Papers.arxiv_2211_16058.lemH4_1`, `Papers.arxiv_2211_16058.lemH4_1_real`,
  `Papers.arxiv_2211_16058.lemH4_1_intervalIntegral`.
- Commensurate real simultaneous tiling theorems & rescaled corollaries:
  `Papers.arxiv_2211_16058.thmA4_1`, `Papers.arxiv_2211_16058.thmA4_3`,
  `Papers.arxiv_2211_16058.thmA4_2`,
  `Papers.arxiv_2211_16058.isLeast_volume_support_simultaneousTile_nat`,
  `Papers.arxiv_2211_16058.not_irrational_div_iff_exists_pos_coprime_mul`,
  `Papers.arxiv_2211_16058.thmA4_1_mul`, `Papers.arxiv_2211_16058.thmA4_3_mul`,
  `Papers.arxiv_2211_16058.thmA4_2_mul`,
  `Papers.arxiv_2211_16058.thmA4_1_of_not_irrational_div`.

## Source correspondence

- : `Papers.arxiv_2211_16058.propH2_1`
- : `Papers.arxiv_2211_16058.thmD1_1`
- : `Papers.arxiv_2211_16058.thmH3_1`, `Papers.arxiv_2211_16058.thmH3_1_ncard`
- : `Papers.arxiv_2211_16058.intBoxConv`, `Papers.arxiv_2211_16058.thmH3_2`
- : `Papers.arxiv_2211_16058.intSlice`
- : `Papers.arxiv_2211_16058.lemH1_1`,
  `Papers.arxiv_2211_16058.simultaneousTile_nat_iff_ae_simultaneousIntTile`
- : `Papers.arxiv_2211_16058.lemH4_1`, `Papers.arxiv_2211_16058.lemH4_1_real`,
  `Papers.arxiv_2211_16058.lemH4_1_intervalIntegral`
- : `Papers.arxiv_2211_16058.thmA4_1`, `Papers.arxiv_2211_16058.thmA4_1_mul`,
  `Papers.arxiv_2211_16058.thmA4_1_of_not_irrational_div`
- : `Papers.arxiv_2211_16058.thmA4_3`, `Papers.arxiv_2211_16058.thmA4_3_mul`
- : `Papers.arxiv_2211_16058.thmA4_2`, `Papers.arxiv_2211_16058.thmA4_2_mul`

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2211_16058

section IntegerProportionality

/-- Euclidean division equivalence `Fin d × ℤ ≃ ℤ` mapping `(j, t) ↦ j + d * t` for `0 < d`. -/
private def cosetEquiv {d : ℕ} (hd : 0 < d) : Fin d × ℤ ≃ ℤ where
  toFun p := (p.1.1 : ℤ) + (d : ℤ) * p.2
  invFun z :=
    ⟨⟨(z % (d : ℤ)).toNat, by
        have hd_pos : (0 : ℤ) < d := Nat.cast_pos.mpr hd
        have := Int.emod_lt_of_pos z hd_pos
        have := Int.emod_nonneg z hd_pos.ne'
        omega⟩,
      z / (d : ℤ)⟩
  left_inv := by
    rintro ⟨⟨j, hj⟩, t⟩
    have hd_pos : (0 : ℤ) < d := Nat.cast_pos.mpr hd
    have hj_nn : (0 : ℤ) ≤ j := Int.natCast_nonneg j
    have hj_lt : (j : ℤ) < d := Nat.cast_lt.mpr hj
    have hmod : ((j : ℤ) + (d : ℤ) * t) % (d : ℤ) = j := by
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hj_nn hj_lt]
    have hdiv : ((j : ℤ) + (d : ℤ) * t) / (d : ℤ) = t := by
      rw [Int.add_mul_ediv_left _ _ hd_pos.ne', Int.ediv_eq_zero_of_lt hj_nn hj_lt, zero_add]
    ext
    · simp [hmod]
    · exact hdiv
  right_inv z := by
    dsimp only
    have hd_pos : (0 : ℤ) < d := Nat.cast_pos.mpr hd
    rw [Int.toNat_of_nonneg (Int.emod_nonneg z hd_pos.ne'), add_comm, Int.mul_ediv_add_emod]

private def cosetSubEquiv {n : ℕ} (hn : 0 < n) : Fin n × ℤ ≃ ℤ :=
  ((Equiv.refl (Fin n)).prodCongr (Equiv.neg ℤ)).trans (cosetEquiv hn)

private lemma cosetSubEquiv_apply {n : ℕ} (hn : 0 < n) (p : Fin n × ℤ) :
    cosetSubEquiv hn p = (p.1.1 : ℤ) - p.2 * (n : ℤ) := by
  change (p.1.1 : ℤ) + (n : ℤ) * (-p.2) = (p.1.1 : ℤ) - p.2 * (n : ℤ); ring

private lemma summable_and_tsum_eq_of_intProg {g : ℤ → ℂ} {n : ℕ} (hn : 0 < n) {p : ℂ}
    (hg : ∀ t : ℤ, Summable (fun k : ℤ ↦ ‖g (t - k * (n : ℤ))‖) ∧
      (∑' k : ℤ, g (t - k * (n : ℤ))) = p) :
    Summable (fun t : ℤ ↦ ‖g t‖) ∧ (∑' t : ℤ, g t) = (n : ℂ) * p := by
  let e := cosetSubEquiv hn
  have hslice_norm : ∀ r : Fin n,
      Summable (fun q : Fin n × ℤ ↦ if q.1 = r then ‖g (e q)‖ else 0) := fun r ↦ by
    let ι : ℤ → Fin n × ℤ := fun k ↦ (r, k)
    have hι : Function.Injective ι := fun _ _ h ↦ (Prod.mk.inj h).2
    rw [← hι.summable_iff fun q hq ↦ by
      have hne : q.1 ≠ r := fun hr ↦ hq ⟨q.2, Prod.ext hr.symm rfl⟩
      simp [hne]]
    exact ((hg (r.1 : ℤ)).1).congr fun k ↦ by simp [ι, e, cosetSubEquiv_apply]
  have hprod_norm : Summable (fun q : Fin n × ℤ ↦ ‖g (e q)‖) :=
    (summable_sum (s := (Finset.univ : Finset (Fin n))) fun r _ ↦ hslice_norm r).congr
      fun q ↦ by simp
  have hprod_g : Summable (fun q : Fin n × ℤ ↦ g (e q)) := hprod_norm.of_norm
  refine ⟨e.summable_iff.mp hprod_norm, ?_⟩
  rw [← e.tsum_eq, hprod_g.tsum_prod, tsum_fintype]
  have hinner : ∀ r : Fin n, (∑' k : ℤ, g (e (r, k))) = p := fun r ↦ by
    simpa [e, cosetSubEquiv_apply] using (hg (r.1 : ℤ)).2
  simp [hinner]

/-- If `g : ℤ → ℂ` simultaneously tiles `ℤ` along `nℤ` and `mℤ` (`0 < n`, `0 < m`) at levels
`p` and `q`, then `g` is absolutely summable (`g ∈ ℓ¹(ℤ)`), its series sums to both `n * p` and
`m * q`, and `(p, q)` is proportional to `(m, n)`. -/
theorem propH2_1 {g : ℤ → ℂ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p q : ℂ}
    (hg : SimultaneousIntTile g n m p q) :
    Summable (fun t : ℤ ↦ ‖g t‖) ∧
      (∑' t : ℤ, g t) = (n : ℂ) * p ∧
      (∑' t : ℤ, g t) = (m : ℂ) * q ∧
      IsProportionalVec (p, q) ((m : ℂ), (n : ℂ)) := by
  rw [simultaneousIntTile_iff] at hg
  obtain ⟨hsum, hnp⟩ := summable_and_tsum_eq_of_intProg hn hg.1
  obtain ⟨-, hmq⟩ := summable_and_tsum_eq_of_intProg hm hg.2
  have hmn_ne : ((m : ℂ), (n : ℂ)) ≠ 0 := fun h ↦
    (Nat.cast_ne_zero.mpr hn.ne') (congrArg Prod.snd h)
  refine ⟨hsum, hnp, hmq, (isProportionalVec_iff_mul_eq hmn_ne).mpr ?_⟩
  linear_combination hnp.symm.trans hmq

/-- Complex rectangular matrix support lower bound: for any `n × m` complex matrix `M` whose row
sums equal `m` and whose column sums equal `n`, at least `n + m - Nat.gcd n m` entries of `M` are
nonzero. -/
theorem thmD1_1 {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ)
    (hrow : ∀ i, ∑ j, M i j = (m : ℂ)) (hcol : ∀ j, ∑ i, M i j = (n : ℂ)) :
    n + m - Nat.gcd n m ≤ M.entrySupport.ncard := by
  simpa using Matrix.card_add_card_sub_gcd_le_ncard_entrySupport (A := M)
    (by simpa using hcol) (by simpa using hrow)

end IntegerProportionality

section IntegerSupportLowerBound

private def finEquivZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i.1 : ZMod n)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv i := by ext; exact ZMod.val_natCast_of_lt i.2
  right_inv x := ZMod.natCast_zmod_val x

private lemma tsum_zmod_fiber_eq {g : ℤ → ℂ} {n : ℕ} (hn : 0 < n) {p : ℂ}
    (hg : ∀ t : ℤ, Summable (fun k : ℤ ↦ ‖g (t - k * (n : ℤ))‖) ∧
      (∑' k : ℤ, g (t - k * (n : ℤ))) = p)
    (i : ZMod n) :
    (∑' t : {t : ℤ | (t : ZMod n) = i}, g t.1) = p := by
  have : NeZero n := ⟨hn.ne'⟩
  have hn0 : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let a : ℤ := (i.val : ℤ)
  have ha_cast : (a : ZMod n) = i := by simp [a]
  let ψ : ℤ ≃ {t : ℤ | (t : ZMod n) = i} :=
    { toFun := fun k ↦ ⟨a - k * (n : ℤ), by simp [ha_cast]⟩
      invFun := fun t ↦ (a - t.1) / (n : ℤ)
      left_inv := fun k ↦ by
        dsimp only
        have heq : a - (a - k * (n : ℤ)) = (n : ℤ) * k := by ring
        rw [heq, Int.mul_ediv_cancel_left _ hn0]
      right_inv := fun ⟨t, ht⟩ ↦ by
        ext
        dsimp only at ht ⊢
        have hzero : ((a - t : ℤ) : ZMod n) = 0 := by rw [Int.cast_sub, ha_cast, ht, sub_self]
        rw [Int.ediv_mul_cancel ((ZMod.intCast_zmod_eq_zero_iff_dvd (a - t) n).mp hzero)]; ring }
  rw [← ψ.tsum_eq]
  exact (hg a).2

private lemma sum_tsum_fiber_partition {g : ℤ → ℂ} (hg : Summable (fun t : ℤ ↦ ‖g t‖))
    (P : ℤ → Prop) {β : Type*} [Fintype β] (π : ℤ → β) :
    (∑ b : β, ∑' t : {t : ℤ | P t ∧ π t = b}, g t.1) = ∑' t : {t : ℤ | P t}, g t.1 := by
  let σ : (Σ b : β, {t : ℤ | P t ∧ π t = b}) ≃ {t : ℤ | P t} :=
    { toFun := fun x ↦ ⟨x.2.1, x.2.2.1⟩
      invFun := fun t ↦ ⟨π t.1, ⟨t.1, t.2, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, _, htb⟩⟩ ↦ by subst htb; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsig_sum : Summable (fun x : (Σ b : β, {t : ℤ | P t ∧ π t = b}) ↦ g (σ x).1) :=
    σ.summable_iff.mpr (hg.subtype P).of_norm
  rw [← σ.tsum_eq, hsig_sum.tsum_sigma, tsum_fintype]
  rfl

private lemma coprime_encard_support_ge {g : ℤ → ℂ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime n m) (hg : SimultaneousIntTile g n m (m : ℂ) (n : ℂ)) :
    ((n + m - 1 : ℕ) : ℕ∞) ≤ (Function.support g).encard := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨hg_norm, -, -, -⟩ := propH2_1 hn hm hg
  rw [simultaneousIntTile_iff] at hg
  let φ : ZMod (n * m) ≃+* ZMod n × ZMod m := ZMod.chineseRemainder hcop
  let h : ZMod (n * m) → ℂ := fun z ↦ ∑' t : {t : ℤ | (t : ZMod (n * m)) = z}, g t.1
  let Mz : Matrix (ZMod n) (ZMod m) ℂ := Matrix.of fun i j ↦ h (φ.symm (i, j))
  have hMz_eq : ∀ (i : ZMod n) (j : ZMod m),
      Mz i j = ∑' t : {t : ℤ | (t : ZMod n) = i ∧ (t : ZMod m) = j}, g t.1 := fun i j ↦ by
    have hset : {t : ℤ | (t : ZMod (n * m)) = φ.symm (i, j)} =
        {t : ℤ | (t : ZMod n) = i ∧ (t : ZMod m) = j} := by
      ext t; simp only [mem_ofPred_eq]
      have hiff : (t : ZMod (n * m)) = φ.symm (i, j) ↔ φ (t : ZMod (n * m)) = (i, j) :=
        ⟨fun ht ↦ by rw [ht, φ.apply_symm_apply], fun ht ↦ by rw [← ht, φ.symm_apply_apply]⟩
      rw [hiff, map_intCast]; exact Prod.ext_iff
    change (∑' t : {t : ℤ | (t : ZMod (n * m)) = φ.symm (i, j)}, g t.1) = _; rw [hset]
  have hrow_z : ∀ i : ZMod n, ∑ j : ZMod m, Mz i j = (m : ℂ) := fun i ↦ by
    simp_rw [hMz_eq i]
    rw [sum_tsum_fiber_partition hg_norm (fun t : ℤ ↦ (t : ZMod n) = i) (fun t ↦ (t : ZMod m))]
    exact tsum_zmod_fiber_eq hn hg.1 i
  have hcol_z : ∀ j : ZMod m, ∑ i : ZMod n, Mz i j = (n : ℂ) := fun j ↦ by
    have hswap : ∀ i : ZMod n,
        Mz i j = ∑' t : {t : ℤ | (t : ZMod m) = j ∧ (t : ZMod n) = i}, g t.1 := fun i ↦ by
      rw [hMz_eq i j]
      have hset : {t : ℤ | (t : ZMod n) = i ∧ (t : ZMod m) = j} =
          {t : ℤ | (t : ZMod m) = j ∧ (t : ZMod n) = i} := by ext; exact and_comm
      rw [hset]
    simp_rw [hswap]
    rw [sum_tsum_fiber_partition hg_norm (fun t : ℤ ↦ (t : ZMod m) = j) (fun t ↦ (t : ZMod n))]
    exact tsum_zmod_fiber_eq hm hg.2 j
  let en := finEquivZMod n
  let em := finEquivZMod m
  let M : Matrix (Fin n) (Fin m) ℂ := Mz.submatrix en em
  have hlb_M : n + m - 1 ≤ Mz.entrySupport.ncard := by
    have h1 := thmD1_1 M
      (fun i ↦ by
        change ∑ j, Mz (en i) (em j) = (m : ℂ)
        rw [em.sum_comp (fun j ↦ Mz (en i) j), hrow_z])
      (fun j ↦ by
        change ∑ i, Mz (en i) (em j) = (n : ℂ)
        rw [en.sum_comp (fun i ↦ Mz i (em j)), hcol_z])
    rwa [hcop.gcd_eq_one, Matrix.ncard_entrySupport_submatrix_equiv] at h1
  have hex_witness : ∀ p : ZMod n × ZMod m,
      ∃ t : ℤ, p ∈ Mz.entrySupport →
        ((t : ZMod n) = p.1 ∧ (t : ZMod m) = p.2) ∧ t ∈ Function.support g := by
    rintro ⟨i, j⟩
    by_cases hp : (i, j) ∈ Mz.entrySupport
    · have hp' : Mz i j ≠ 0 := hp
      rw [hMz_eq i j] at hp'
      have hex : ∃ t : ℤ, ((t : ZMod n) = i ∧ (t : ZMod m) = j) ∧ t ∈ Function.support g := by
        by_contra! hall; apply hp'
        simp_rw [fun t : {t : ℤ | (t : ZMod n) = i ∧ (t : ZMod m) = j} ↦
          Function.notMem_support.mp (hall t.1 t.2), tsum_zero]
      obtain ⟨t, ht⟩ := hex; exact ⟨t, fun _ ↦ ht⟩
    · exact ⟨0, fun hmem ↦ absurd hmem hp⟩
  choose τ hτ using hex_witness
  have hτ_injOn : Mz.entrySupport.InjOn τ := fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext
    ((hτ p₁ hp₁).1.1.symm.trans (heq ▸ (hτ p₂ hp₂).1.1))
    ((hτ p₁ hp₁).1.2.symm.trans (heq ▸ (hτ p₂ hp₂).1.2))
  calc
    ((n + m - 1 : ℕ) : ℕ∞) ≤ (Mz.entrySupport.ncard : ℕ∞) := ENat.natCast_le_natCast.mpr hlb_M
    _ = Mz.entrySupport.encard := (Set.toFinite Mz.entrySupport).cast_ncard_eq
    _ = (τ '' Mz.entrySupport).encard := hτ_injOn.encard_image.symm
    _ ≤ (Function.support g).encard := Set.encard_le_encard (by
      rintro _ ⟨p, hp, rfl⟩; exact (hτ p hp).2)

private lemma encard_biUnion_finset {ι α : Type*} {s : Finset ι} {A : ι → Set α}
    (hdisj : (s : Set ι).PairwiseDisjoint A) :
    (⋃ i ∈ s, A i).encard = ∑ i ∈ s, (A i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj_a : Disjoint (A a) (⋃ i ∈ s, A i) := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Set.encard_union_eq hdisj_a,
      ih (hdisj.subset (Finset.subset_insert a s)), Finset.sum_insert ha]

/-- **Sharp integer-tiling support lower bound**: if `g : ℤ → ℂ` simultaneously tiles `ℤ` along
`nℤ` and `mℤ` (`0 < n`, `0 < m`) with a nonzero tiling level vector `(p, q) ≠ 0`, then
`((n + m - Nat.gcd n m : ℕ) : ℕ∞) ≤ (Function.support g).encard`. -/
theorem thmH3_1 {g : ℤ → ℂ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p q : ℂ}
    (hpq : (p, q) ≠ 0) (hg : SimultaneousIntTile g n m p q) :
    ((n + m - Nat.gcd n m : ℕ) : ℕ∞) ≤ (Function.support g).encard := by
  obtain ⟨-, hnp, hmq, -⟩ := propH2_1 hn hm hg
  have hnm_eq : (n : ℂ) * p = (m : ℂ) * q := hnp.symm.trans hmq
  have hp0 : p ≠ 0 := fun hp0 ↦ by
    rw [hp0, mul_zero] at hnm_eq
    exact hpq (Prod.ext hp0 ((mul_eq_zero.mp hnm_eq.symm).resolve_left
      (Nat.cast_ne_zero.mpr hm.ne')))
  let d := Nat.gcd n m; let n' := n / d; let m' := m / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left m hn
  have hn_eq : d * n' = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)
  have hm_eq : d * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)
  have hn' : 0 < n' := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)) hd
  have hm' : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right n m)) hd
  have hcop : Nat.Coprime n' m' := Nat.coprime_div_gcd_div_gcd hd
  let c : ℂ := ((m' : ℕ) : ℂ) / p
  have hc_ne : c ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hm'.ne') hp0
  have hcp : c * p = (m' : ℂ) := div_mul_cancel₀ _ hp0
  have hcq : c * q = (n' : ℂ) := by
    have hcross' : (n' : ℂ) * p = (m' : ℂ) * q := mul_left_cancel₀
      (Nat.cast_ne_zero.mpr hd.ne' : (d : ℂ) ≠ 0) <| by
        calc
          (d : ℂ) * ((n' : ℂ) * p) = (((d * n' : ℕ) : ℂ)) * p := by push_cast; ring
          _ = (((d * m' : ℕ) : ℂ)) * q := by rw [hn_eq, hm_eq, hnm_eq]
          _ = (d : ℂ) * ((m' : ℂ) * q) := by push_cast; ring
    rw [div_mul_eq_mul_div, ← hcross', mul_div_cancel_right₀ _ hp0]
  let gs : Fin d → ℤ → ℂ := fun j t ↦ g ((j.1 : ℤ) + (d : ℤ) * t)
  have hgs_lb : ∀ j : Fin d, ((n' + m' - 1 : ℕ) : ℕ∞) ≤ (Function.support (gs j)).encard := by
    intro j
    have hj_tile : SimultaneousIntTile (gs j) n' m' p q := by
      rw [simultaneousIntTile_iff] at hg ⊢
      refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
      · have heq : ∀ k : ℤ, (j.1 : ℤ) + (d : ℤ) * (t - k * (n' : ℤ)) =
            ((j.1 : ℤ) + (d : ℤ) * t) - k * (n : ℤ) := fun k ↦ by rw [← hn_eq]; push_cast; ring
        simpa only [gs, heq] using hg.1 ((j.1 : ℤ) + (d : ℤ) * t)
      · have heq : ∀ k : ℤ, (j.1 : ℤ) + (d : ℤ) * (t - k * (m' : ℤ)) =
            ((j.1 : ℤ) + (d : ℤ) * t) - k * (m : ℤ) := fun k ↦ by rw [← hm_eq]; push_cast; ring
        simpa only [gs, heq] using hg.2 ((j.1 : ℤ) + (d : ℤ) * t)
    have hsupp_smul : Function.support (c • gs j) = Function.support (gs j) := by
      ext t; simp [hc_ne]
    rw [← hsupp_smul]
    exact coprime_encard_support_ge hn' hm' hcop (by simpa only [hcp, hcq] using hj_tile.smul c)
  let A : Fin d → Set ℤ := fun j ↦
    (fun t : ℤ ↦ (j.1 : ℤ) + (d : ℤ) * t) '' Function.support (gs j)
  have hA_enc : ∀ j : Fin d, (A j).encard = (Function.support (gs j)).encard := fun j ↦ by
    have hinj : Function.Injective (fun t : ℤ ↦ (j.1 : ℤ) + (d : ℤ) * t) := fun t₁ t₂ h ↦
      (Prod.mk.inj ((cosetEquiv hd).injective h)).2
    exact hinj.encard_image _
  have hA_disj : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint A := by
    intro j₁ _ j₂ _ hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, -, rfl⟩ ⟨_, -, heq⟩
    exact hne (Prod.mk.inj ((cosetEquiv hd).injective heq.symm)).1
  have hA_union : (⋃ j ∈ (Finset.univ : Finset (Fin d)), A j) = Function.support g := by
    ext z
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion, A, mem_image, Function.mem_support, gs]
    refine ⟨by rintro ⟨_, _, hzt, rfl⟩; exact hzt, fun hz ↦ ?_⟩
    let p := (cosetEquiv hd).symm z
    have hp : (p.1.1 : ℤ) + (d : ℤ) * p.2 = z := (cosetEquiv hd).apply_symm_apply z
    exact ⟨p.1, p.2, hp.symm ▸ hz, hp⟩
  have hnat_ident : d * (n' + m' - 1) = n + m - d := by
    rw [Nat.mul_sub_left_distrib, mul_add, mul_one, hn_eq, hm_eq]
  rw [← hA_union, encard_biUnion_finset hA_disj]
  calc
    ((n + m - d : ℕ) : ℕ∞) = ((d * (n' + m' - 1) : ℕ) : ℕ∞) := by rw [hnat_ident]
    _ = ∑ _j ∈ (Finset.univ : Finset (Fin d)), ((n' + m' - 1 : ℕ) : ℕ∞) := by simp
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin d)), (A j).encard :=
        Finset.sum_le_sum fun j _ ↦ (hA_enc j).symm ▸ hgs_lb j

/-- Finite-support `Set.ncard` specialization of `thmH3_1`: when `Function.support g` is finite,
`n + m - Nat.gcd n m ≤ (Function.support g).ncard`. -/
theorem thmH3_1_ncard {g : ℤ → ℂ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p q : ℂ}
    (hpq : (p, q) ≠ 0) (hg : SimultaneousIntTile g n m p q)
    (hfin : (Function.support g).Finite) :
    n + m - Nat.gcd n m ≤ (Function.support g).ncard := by
  have henc := thmH3_1 hn hm hpq hg
  rw [← hfin.cast_ncard_eq] at henc
  exact ENat.natCast_le_natCast.mp henc

end IntegerSupportLowerBound

section IntegerMinimalSupportWitness

private def natBoxConv (a b : ℕ) (q : ℤ) : ℕ :=
  ∑ s ∈ Finset.Ico (0 : ℤ) (b : ℤ), if 0 ≤ q - s ∧ q - s < (a : ℤ) then 1 else 0

private lemma natBoxConv_comm (a b : ℕ) (q : ℤ) :
    natBoxConv a b q = natBoxConv b a q := by
  classical
  dsimp only [natBoxConv]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun s _ ↦ q - s)
    (fun s hs ↦ by simp only [Finset.mem_filter, Finset.mem_Ico] at hs ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun t ht ↦ ⟨q - t, by simp only [Finset.mem_filter, Finset.mem_Ico] at ht ⊢; omega, by ring⟩)
    (fun _ _ ↦ rfl)

private lemma natBoxConv_ne_zero_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (q : ℤ) :
    natBoxConv a b q ≠ 0 ↔ 0 ≤ q ∧ q < (a : ℤ) + (b : ℤ) - 1 := by
  dsimp only [natBoxConv]
  constructor
  · intro hne
    obtain ⟨s, hs, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finset.mem_Ico] at hs
    split_ifs at hterm with hqs
    · omega
    · exact absurd rfl hterm
  · rintro ⟨hq0, hq_lt⟩
    let s₀ : ℤ := min q ((b : ℤ) - 1)
    have hs₀_le : s₀ ≤ q := min_le_left q ((b : ℤ) - 1)
    have hs₀_le_b : s₀ ≤ (b : ℤ) - 1 := min_le_right q ((b : ℤ) - 1)
    have hs₀_ge : q ≤ (b : ℤ) - 1 → s₀ = q := min_eq_left
    have hs₀_ge' : (b : ℤ) - 1 ≤ q → s₀ = (b : ℤ) - 1 := min_eq_right
    have hs₀_mem : s₀ ∈ Finset.Ico (0 : ℤ) (b : ℤ) := by rw [Finset.mem_Ico]; omega
    have hqs₀ : 0 ≤ q - s₀ ∧ q - s₀ < (a : ℤ) := by omega
    let termNat : ℤ → ℕ := fun s ↦ if 0 ≤ q - s ∧ q - s < (a : ℤ) then 1 else 0
    have hterm_s₀ : termNat s₀ = 1 := by
      dsimp only [termNat]
      split_ifs
      rfl
    have hle : 1 ≤ ∑ s ∈ Finset.Ico (0 : ℤ) (b : ℤ), termNat s := by
      rw [← hterm_s₀]
      exact Finset.single_le_sum (f := termNat) (fun _ _ ↦ Nat.zero_le _) hs₀_mem
    dsimp only [termNat] at hle; omega

private lemma tsum_finset_sum_complex {ι : Type*} (S : Finset ι) (f : ι → ℤ → ℂ)
    (hf : ∀ i ∈ S, Summable (f i)) :
    (∑' k : ℤ, ∑ i ∈ S, f i k) = ∑ i ∈ S, ∑' k : ℤ, f i k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ha_sum : Summable (f a) := hf a (Finset.mem_insert_self a S)
    have hS_sum : Summable (fun k : ℤ ↦ ∑ i ∈ S, f i k) :=
      summable_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [ha_sum.tsum_add hS_sum, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma summable_and_tsum_natBoxConv {a b : ℕ} (ha : 0 < a) (q : ℤ) :
    Summable (fun k : ℤ ↦ ‖(natBoxConv a b (q - k * (a : ℤ)) : ℂ)‖) ∧
      (∑' k : ℤ, (natBoxConv a b (q - k * (a : ℤ)) : ℂ)) = (b : ℂ) := by
  have ha_pos : (0 : ℤ) < a := Nat.cast_pos.mpr ha
  have hsingle : ∀ (u : ℤ) (k : ℤ),
      (0 ≤ u - k * (a : ℤ) ∧ u - k * (a : ℤ) < (a : ℤ)) ↔ k = u / (a : ℤ) := fun u k ↦ by
    constructor
    · rintro ⟨h0, hlt⟩
      have heq : u = (u - k * (a : ℤ)) + (a : ℤ) * k := by ring
      rw [heq, Int.add_mul_ediv_left _ _ ha_pos.ne', Int.ediv_eq_zero_of_lt h0 hlt, zero_add]
    · rintro rfl
      have hdiv : u - u / (a : ℤ) * (a : ℤ) = u % (a : ℤ) := by
        linear_combination (Int.mul_ediv_add_emod u (a : ℤ)).symm
      rw [hdiv]
      exact ⟨Int.emod_nonneg u ha_pos.ne', Int.emod_lt_of_pos u ha_pos⟩
  let term : ℤ → ℤ → ℂ := fun s k ↦
    if 0 ≤ (q - s) - k * (a : ℤ) ∧ (q - s) - k * (a : ℤ) < (a : ℤ) then 1 else 0
  have hterm_eq : ∀ k : ℤ, (natBoxConv a b (q - k * (a : ℤ)) : ℂ) =
      ∑ s ∈ Finset.Ico (0 : ℤ) (b : ℤ), term s k := fun k ↦ by
    dsimp only [natBoxConv, term]; push_cast
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have harg : q - k * (a : ℤ) - s = (q - s) - k * (a : ℤ) := by ring
    simp [harg]
  have hterm_sum : ∀ s : ℤ, Summable (fun k : ℤ ↦ term s k) := fun s ↦ by
    refine summable_of_ne_finset_zero (s := {(q - s) / (a : ℤ)}) fun k hk ↦ ?_
    rw [Finset.mem_singleton] at hk
    dsimp only [term]
    split_ifs with hc
    · exact absurd ((hsingle (q - s) k).mp hc) hk
    · rfl
  have hterm_tsum : ∀ s : ℤ, (∑' k : ℤ, term s k) = 1 := fun s ↦ by
    rw [tsum_eq_single ((q - s) / (a : ℤ))]
    · dsimp only [term]
      split_ifs with hc
      · rfl
      · exact absurd ((hsingle (q - s) _).mpr rfl) hc
    · intro k hk
      dsimp only [term]
      split_ifs with hc
      · exact absurd ((hsingle (q - s) k).mp hc) hk
      · rfl
  have hsum_c : Summable (fun k : ℤ ↦ (natBoxConv a b (q - k * (a : ℤ)) : ℂ)) := by
    simp_rw [hterm_eq]; exact summable_sum fun s _ ↦ hterm_sum s
  refine ⟨summable_norm_iff.mpr hsum_c, ?_⟩
  simp_rw [hterm_eq]
  rw [tsum_finset_sum_complex (Finset.Ico (0 : ℤ) (b : ℤ)) term (fun s _ ↦ hterm_sum s)]
  simp [hterm_tsum]

/-- Explicit minimal-support simultaneous integer tile for arithmetic progressions `nℤ` and `mℤ`:
for `d = Nat.gcd n m`, `n' = n / d`, `m' = m / d`, and `q = t / d`, `intBoxConv n m t` equals
`d` times the discrete convolution `(𝟏_{[0, n')} * 𝟏_{[0, m')})(q)`. -/
def intBoxConv (n m : ℕ) (t : ℤ) : ℂ :=
  let d := Nat.gcd n m
  ((d * ∑ s ∈ Finset.Ico (0 : ℤ) ((m / d : ℕ) : ℤ),
    if 0 ≤ t / (d : ℤ) - s ∧ t / (d : ℤ) - s < ((n / d : ℕ) : ℤ) then 1 else 0 : ℕ) : ℂ)

theorem intBoxConv_def (n m : ℕ) (t : ℤ) :
    intBoxConv n m t = ((Nat.gcd n m * ∑ s ∈ Finset.Ico (0 : ℤ) ((m / Nat.gcd n m : ℕ) : ℤ),
      if 0 ≤ t / (Nat.gcd n m : ℤ) - s ∧ t / (Nat.gcd n m : ℤ) - s < ((n / Nat.gcd n m : ℕ) : ℤ)
      then 1 else 0 : ℕ) : ℂ) := rfl

@[simp, grind =]
theorem intBoxConv_apply (n m : ℕ) (t : ℤ) :
    intBoxConv n m t = ((Nat.gcd n m * ∑ s ∈ Finset.Ico (0 : ℤ) ((m / Nat.gcd n m : ℕ) : ℤ),
      if 0 ≤ t / (Nat.gcd n m : ℤ) - s ∧ t / (Nat.gcd n m : ℤ) - s < ((n / Nat.gcd n m : ℕ) : ℤ)
      then 1 else 0 : ℕ) : ℂ) := rfl

private lemma intBoxConv_eq_mul_natBoxConv (n m : ℕ) (t : ℤ) :
    intBoxConv n m t =
      (Nat.gcd n m : ℂ) *
        (natBoxConv (n / Nat.gcd n m) (m / Nat.gcd n m) (t / (Nat.gcd n m : ℤ)) : ℂ) := by
  rw [intBoxConv_apply, Nat.cast_mul]; rfl

/-- `intBoxConv n m` takes nonnegative real values at every integer `t`. -/
theorem intBoxConv_nonneg (n m : ℕ) (t : ℤ) :
    0 ≤ (intBoxConv n m t).re ∧ (intBoxConv n m t).im = 0 := by
  rw [intBoxConv_apply]
  exact ⟨Nat.cast_nonneg _, Complex.natCast_im _⟩

/-- Exact consecutive-integer support of `intBoxConv n m` for `0 < n` and `0 < m`. -/
theorem support_intBoxConv {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Function.support (intBoxConv n m) =
      ((Finset.Ico (0 : ℤ) (n + m - Nat.gcd n m : ℤ) : Finset ℤ) : Set ℤ) := by
  let d := Nat.gcd n m; let n' := n / d; let m' := m / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left m hn
  have hd_pos : (0 : ℤ) < d := Nat.cast_pos.mpr hd
  have hn_eq : d * n' = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)
  have hm_eq : d * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)
  have hn' : 0 < n' := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)) hd
  have hm' : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right n m)) hd
  ext t
  rw [Function.mem_support, intBoxConv_eq_mul_natBoxConv, mul_ne_zero_iff,
    and_iff_right (Nat.cast_ne_zero.mpr hd.ne'), Nat.cast_ne_zero,
    natBoxConv_ne_zero_iff hn' hm', Finset.coe_Ico, Set.mem_Ico]
  have hmod0 : 0 ≤ t % (d : ℤ) := Int.emod_nonneg t hd_pos.ne'
  have hmod_lt : t % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos t hd_pos
  have hn_z : (d : ℤ) * (n' : ℤ) = (n : ℤ) := by exact_mod_cast hn_eq
  have hm_z : (d : ℤ) * (m' : ℤ) = (m : ℤ) := by exact_mod_cast hm_eq
  let q := t / (d : ℤ); let r := t % (d : ℤ)
  change (0 ≤ q ∧ q < (n' : ℤ) + (m' : ℤ) - 1) ↔ 0 ≤ t ∧ t < (n : ℤ) + (m : ℤ) - (d : ℤ)
  have ht_eq : t = (d : ℤ) * q + r := (Int.mul_ediv_add_emod t (d : ℤ)).symm
  constructor
  · rintro ⟨hq0, hq_lt⟩
    have hmul_le := Int.mul_le_mul_of_nonneg_left (by omega : q ≤ (n' : ℤ) + (m' : ℤ) - 2) hd_pos.le
    have hmul_nn := Int.mul_nonneg hd_pos.le hq0
    have hexp : (d : ℤ) * ((n' : ℤ) + (m' : ℤ) - 2) = (n : ℤ) + (m : ℤ) - 2 * (d : ℤ) := by
      linear_combination hn_z + hm_z
    omega
  · rintro ⟨ht0, ht_lt⟩
    have hq0 : 0 ≤ q := by
      by_contra hlt
      have := Int.mul_le_mul_of_nonneg_left (by omega : q ≤ -1) hd_pos.le; omega
    have hq_lt : q < (n' : ℤ) + (m' : ℤ) - 1 := by
      by_contra hge
      have hmul_ge :=
        Int.mul_le_mul_of_nonneg_left (by omega : (n' : ℤ) + (m' : ℤ) - 1 ≤ q) hd_pos.le
      have hexp : (d : ℤ) * ((n' : ℤ) + (m' : ℤ) - 1) = (n : ℤ) + (m : ℤ) - (d : ℤ) := by
        linear_combination hn_z + hm_z
      omega
    exact ⟨hq0, hq_lt⟩

/-- For `0 < n` and `0 < m`, `intBoxConv n m` simultaneously tiles `ℤ` along `nℤ` and `mℤ` at
levels `m` and `n`. -/
theorem simultaneousIntTile_intBoxConv {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    SimultaneousIntTile (intBoxConv n m) n m (m : ℂ) (n : ℂ) := by
  let d := Nat.gcd n m; let n' := n / d; let m' := m / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left m hn
  have hd0 : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hn_eq : d * n' = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)
  have hm_eq : d * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)
  have hn' : 0 < n' := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)) hd
  have hm' : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right n m)) hd
  rw [simultaneousIntTile_iff]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hquot : ∀ k : ℤ, (t - k * (n : ℤ)) / (d : ℤ) = t / (d : ℤ) - k * (n' : ℤ) := fun k ↦ by
      have harg : t - k * (n : ℤ) = t + (d : ℤ) * (-(k * (n' : ℤ))) := by
        rw [← hn_eq]; push_cast; ring
      rw [harg, Int.add_mul_ediv_left _ _ hd0]; ring
    obtain ⟨hsum, htsum⟩ := summable_and_tsum_natBoxConv (b := m') hn' (t / (d : ℤ))
    have hterm : ∀ k : ℤ, intBoxConv n m (t - k * (n : ℤ)) =
        (d : ℂ) * (natBoxConv n' m' (t / (d : ℤ) - k * (n' : ℤ)) : ℂ) := fun k ↦ by
      rw [intBoxConv_eq_mul_natBoxConv, hquot k]
    refine ⟨by simp_rw [hterm, norm_mul]; exact hsum.mul_left _, ?_⟩
    simp_rw [hterm]; rw [tsum_mul_left, htsum, ← Nat.cast_mul, hm_eq]
  · have hquot : ∀ k : ℤ, (t - k * (m : ℤ)) / (d : ℤ) = t / (d : ℤ) - k * (m' : ℤ) := fun k ↦ by
      have harg : t - k * (m : ℤ) = t + (d : ℤ) * (-(k * (m' : ℤ))) := by
        rw [← hm_eq]; push_cast; ring
      rw [harg, Int.add_mul_ediv_left _ _ hd0]; ring
    obtain ⟨hsum, htsum⟩ := summable_and_tsum_natBoxConv (b := n') hm' (t / (d : ℤ))
    have hterm : ∀ k : ℤ, intBoxConv n m (t - k * (m : ℤ)) =
        (d : ℂ) * (natBoxConv m' n' (t / (d : ℤ) - k * (m' : ℤ)) : ℂ) := fun k ↦ by
      rw [intBoxConv_eq_mul_natBoxConv, hquot k, natBoxConv_comm n' m']
    refine ⟨by simp_rw [hterm, norm_mul]; exact hsum.mul_left _, ?_⟩
    simp_rw [hterm]; rw [tsum_mul_left, htsum, ← Nat.cast_mul, hn_eq]

/-- **Sharp minimal-support simultaneous integer tiling**: for any `0 < n` and `0 < m`, there
exists a nonnegative real-valued function `g : ℤ → ℂ` supported on the `n + m - Nat.gcd n m`
consecutive integers `Finset.Ico 0 (n + m - Nat.gcd n m)` that simultaneously tiles `ℤ` along
`nℤ` and `mℤ` at levels `m` and `n`. -/
theorem thmH3_2 {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∃ g : ℤ → ℂ,
      (∀ t : ℤ, 0 ≤ (g t).re ∧ (g t).im = 0) ∧
        Function.support g =
          ((Finset.Ico (0 : ℤ) (n + m - Nat.gcd n m : ℤ) : Finset ℤ) : Set ℤ) ∧
        (Function.support g).Finite ∧
        (Function.support g).ncard = n + m - Nat.gcd n m ∧
        SimultaneousIntTile g n m (m : ℂ) (n : ℂ) := by
  have hsupp := support_intBoxConv hn hm
  have hfin : (Function.support (intBoxConv n m)).Finite := hsupp ▸ Finset.finite_toSet _
  have hncard : (Function.support (intBoxConv n m)).ncard = n + m - Nat.gcd n m := by
    rw [hsupp, Set.ncard_coe_finset, Int.card_Ico, sub_zero]
    have := Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)
    omega
  exact ⟨intBoxConv n m, intBoxConv_nonneg n m, hsupp, hfin, hncard,
    simultaneousIntTile_intBoxConv hn hm⟩

/-- Exact `IsLeast` attainment of `(Function.support g).encard` among all functions `g : ℤ → ℂ`
simultaneously tiling `ℤ` along `nℤ` and `mℤ` with a nonzero level vector. -/
theorem isLeast_encard_support_simultaneousIntTile {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    IsLeast
      {c : ℕ∞ | ∃ (g : ℤ → ℂ) (p q : ℂ), (p, q) ≠ 0 ∧ SimultaneousIntTile g n m p q ∧
        (Function.support g).encard = c}
      ((n + m - Nat.gcd n m : ℕ) : ℕ∞) := by
  refine ⟨?_, fun _ ⟨g, p, q, hpq, hg, heq⟩ ↦ heq ▸ thmH3_1 hn hm hpq hg⟩
  obtain ⟨g, -, -, hfin, hncard, htile⟩ := thmH3_2 hn hm
  have hmn_ne : ((m : ℂ), (n : ℂ)) ≠ 0 := fun h ↦
    (Nat.cast_ne_zero.mpr hn.ne') (congrArg Prod.snd h)
  exact ⟨g, (m : ℂ), (n : ℂ), hmn_ne, htile, by rw [← hfin.cast_ncard_eq, hncard]⟩

end IntegerMinimalSupportWitness

section RealToIntReduction

/-- Integer-coset slice `f_x : ℤ → ℂ` of a real-line function `f : ℝ → ℂ` at basepoint `x : ℝ`,
mapping `t ↦ f (x + t)`. -/
def intSlice (f : ℝ → ℂ) (x : ℝ) (t : ℤ) : ℂ :=
  f (x + t)

theorem intSlice_def (f : ℝ → ℂ) (x : ℝ) :
    intSlice f x = fun t : ℤ ↦ f (x + t) :=
  rfl

@[simp, grind =]
theorem intSlice_apply (f : ℝ → ℂ) (x : ℝ) (t : ℤ) :
    intSlice f x t = f (x + t) :=
  rfl

private lemma ae_forall_int_shift_iff {P : ℝ → Prop} :
    (∀ᵐ y ∂volume, P y) ↔ ∀ᵐ x ∂volume, ∀ t : ℤ, P (x + (t : ℝ)) := by
  rw [ae_all_iff]
  exact ⟨fun h t ↦ (measurePreserving_add_right volume (t : ℝ)).quasiMeasurePreserving.ae h,
    fun h ↦ by simpa using h 0⟩

/-- **Real-to-integer tiling reduction**: a function `f : ℝ → ℂ` tiles `ℝ` along the embedded
integer subset `((↑) : ℤ → ℝ) '' Λ` at level `w` if and only if for Lebesgue almost every `x : ℝ`,
its coset slice `intSlice f x` tiles `ℤ` along `Λ` at level `w`. -/
theorem lemH1_1 {f : ℝ → ℂ} {Λ : Set ℤ} {w : ℂ} :
    TilesReal f (((↑) : ℤ → ℝ) '' Λ) w ↔ ∀ᵐ x ∂volume, TilesInt (intSlice f x) Λ w := by
  let e : Λ ≃ ((↑) : ℤ → ℝ) '' Λ := Equiv.Set.image ((↑) : ℤ → ℝ) Λ Int.cast_injective
  have he : ∀ l : Λ, ((e l : ((↑) : ℤ → ℝ) '' Λ) : ℝ) = (l.1 : ℝ) := fun _ ↦ rfl
  rw [tilesReal_iff]
  have hreal :
      (∀ᵐ y ∂volume, Summable (fun l : ((↑) : ℤ → ℝ) '' Λ ↦ ‖f (y - l)‖) ∧
        (∑' l : ((↑) : ℤ → ℝ) '' Λ, f (y - l)) = w) ↔
      (∀ᵐ y ∂volume, Summable (fun l : Λ ↦ ‖f (y - (l.1 : ℝ))‖) ∧
        (∑' l : Λ, f (y - (l.1 : ℝ))) = w) := by
    refine eventually_congr (Eventually.of_forall fun y ↦ ?_)
    have hsum : Summable (fun l : ((↑) : ℤ → ℝ) '' Λ ↦ ‖f (y - l)‖) ↔
        Summable (fun l : Λ ↦ ‖f (y - (l.1 : ℝ))‖) :=
      e.summable_iff.symm.trans (summable_congr fun l ↦ by simp [he])
    have htsum : (∑' l : ((↑) : ℤ → ℝ) '' Λ, f (y - l)) = ∑' l : Λ, f (y - (l.1 : ℝ)) :=
      (e.tsum_eq _).symm.trans (tsum_congr fun l ↦ by simp [he])
    rw [hsum, htsum]
  rw [hreal, ae_forall_int_shift_iff]
  refine eventually_congr (Eventually.of_forall fun x ↦ ?_)
  rw [tilesInt_iff]
  refine forall_congr' fun t ↦ ?_
  have harg : ∀ l : Λ, x + ((t - l.1 : ℤ) : ℝ) = (x + (t : ℝ)) - (l.1 : ℝ) := fun _ ↦ by
    push_cast; ring
  simp only [intSlice_apply, harg]

/-- Simultaneous real tiling along `nℤ` and `mℤ` holds if and only if for Lebesgue almost every
`x : ℝ`, the integer slice `intSlice f x` simultaneously tiles `ℤ` along `nℤ` and `mℤ` at the
same levels. -/
theorem simultaneousTile_nat_iff_ae_simultaneousIntTile {f : ℝ → ℂ} {n m : ℕ} {p q : ℂ} :
    SimultaneousTile f (n : ℝ) (m : ℝ) p q ↔
      ∀ᵐ x ∂volume, SimultaneousIntTile (intSlice f x) n m p q := by
  have hprog : ∀ (k₀ : ℕ) (w : ℂ), TilesProgReal f (k₀ : ℝ) w ↔
      ∀ᵐ x ∂volume, ∀ t : ℤ, Summable (fun k : ℤ ↦ ‖intSlice f x (t - k * (k₀ : ℤ))‖) ∧
        (∑' k : ℤ, intSlice f x (t - k * (k₀ : ℤ))) = w := fun k₀ w ↦ by
    rw [tilesProgReal_iff, ae_forall_int_shift_iff]
    refine eventually_congr (Eventually.of_forall fun x ↦ forall_congr' fun t ↦ ?_)
    have harg : ∀ k : ℤ,
        x + ((t - k * (k₀ : ℤ) : ℤ) : ℝ) = (x + (t : ℝ)) - (k : ℝ) * (k₀ : ℝ) := fun _ ↦ by
      push_cast; ring
    simp only [intSlice_apply, harg]
  rw [simultaneousTile_iff, hprog n p, hprog m q, ← eventually_and]
  exact eventually_congr (Eventually.of_forall fun _ ↦ simultaneousIntTile_iff.symm)

/-- **Unconditional `ℝ≥0∞` Tonelli support-counting identity**: for any measurable function
`f : ℝ → ℂ`, the Lebesgue measure of `Function.support f` equals the lower integral over `[0, 1)`
of the extended cardinality `(Function.support (intSlice f x)).encard`. -/
theorem lemH4_1 {f : ℝ → ℂ} (hf : Measurable f) :
    volume (Function.support f) =
      ∫⁻ x in Set.Ico (0 : ℝ) 1, ((Function.support (intSlice f x)).encard : ℝ≥0∞) := by
  let Ω : Set ℝ := Function.support f
  have hΩ : MeasurableSet Ω := hf (measurableSet_singleton (0 : ℂ)).compl
  let g : ℝ → ℝ≥0∞ := Ω.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hΩ
  have hunfold := AddCircle.lintegral_Ioc_tsum_add_mul (p := (1 : ℝ)) hg.aemeasurable 0
  rw [zero_add, lintegral_indicator hΩ, setLIntegral_one] at hunfold
  rw [← hunfold, ← setLIntegral_congr Ico_ae_eq_Ioc]
  refine setLIntegral_congr_fun measurableSet_Ico fun x _ ↦ ?_
  have henc := AddCircle.automorphize_indicator_one_coe_eq_encard (p := (1 : ℝ)) Ω x
  rw [AddCircle.automorphize_coe_eq_tsum_add_mul] at henc
  have hset : {k : ℤ | x + (k : ℝ) * 1 ∈ Ω} = Function.support (intSlice f x) := by
    ext k; simp [Ω, intSlice_apply]
  simpa only [g, hset] using henc

/-- **Finite-measure `intervalIntegral` support-counting identity**: when `f : ℝ → ℂ` is
measurable and `volume (Function.support f) ≠ ⊤`, the fiber-cardinality map
`x ↦ ((Function.support (intSlice f x)).ncard : ℝ)` is interval-integrable on `0..1` and its
integral equals `(volume (Function.support f)).toReal`. -/
theorem lemH4_1_real {f : ℝ → ℂ} (hf : Measurable f)
    (hfin : volume (Function.support f) ≠ ⊤) :
    IntervalIntegrable (fun x : ℝ ↦ ((Function.support (intSlice f x)).ncard : ℝ)) volume 0 1 ∧
      (volume (Function.support f)).toReal =
        ∫ x in (0 : ℝ)..1, ((Function.support (intSlice f x)).ncard : ℝ) := by
  let Ω : Set ℝ := Function.support f
  have hΩ : MeasurableSet Ω := hf (measurableSet_singleton (0 : ℂ)).compl
  let gr : ℝ → ℝ := Ω.indicator (fun _ ↦ (1 : ℝ))
  have hgr_int : Integrable gr volume := (integrableOn_const hfin).integrable_indicator hΩ
  have hae_fin : ∀ᵐ x : ℝ, (Function.support (intSlice f x)).Finite := by
    filter_upwards [AddCircle.ae_real_finite_mem_add_mul_of_measure_ne_top (p := (1 : ℝ)) hfin]
      with x hx
    have hset : {k : ℤ | x + (k : ℝ) * 1 ∈ Ω} = Function.support (intSlice f x) := by
      ext k; simp [Ω, intSlice_apply]
    exact hset ▸ hx
  have hae_eq : (fun x : ℝ ↦ ∑' k : ℤ, gr (x + k)) =ᵐ[volume]
      fun x : ℝ ↦ ((Function.support (intSlice f x)).ncard : ℝ) := by
    filter_upwards [hae_fin] with x hfx
    let F : Finset ℤ := hfx.toFinset
    have htsum : (∑' k : ℤ, gr (x + k)) = ∑ k ∈ F, gr (x + k) :=
      tsum_eq_sum fun k hk ↦ indicator_of_notMem (by simpa [F, Ω, intSlice_apply] using hk) _
    have hsum : (∑ k ∈ F, gr (x + k)) = (F.card : ℝ) := by
      have h1 : ∀ k ∈ F, gr (x + k) = 1 := fun k hk ↦
        indicator_of_mem (by simpa [F, Ω, intSlice_apply] using hk) _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [htsum, hsum, ← Set.ncard_coe_finset F, hfx.coe_toFinset]
  have hint_tsum : IntervalIntegrable (fun x : ℝ ↦ ∑' k : ℤ, gr (x + k)) volume 0 1 := by
    simpa only [mul_one] using
      AddCircle.intervalIntegrable_tsum_add_mul (p := (1 : ℝ)) hgr_int 0 1
  have hunfold := UnitAddCircle.intervalIntegral_tsum_add hgr_int 0
  rw [zero_add, integral_indicator hΩ, setIntegral_const, measureReal_def, smul_eq_mul,
    mul_one] at hunfold
  exact ⟨hint_tsum.congr_ae (ae_restrict_of_ae hae_eq),
    hunfold.symm.trans (intervalIntegral.integral_congr_ae (hae_eq.mono fun _ hx _ ↦ hx))⟩

/-- Direct real interval-integral identity `(volume (Function.support f)).toReal =
∫ x in 0..1, ((Function.support (intSlice f x)).ncard : ℝ)` when `f` is measurable and
`volume (Function.support f) ≠ ⊤`. -/
theorem lemH4_1_intervalIntegral {f : ℝ → ℂ} (hf : Measurable f)
    (hfin : volume (Function.support f) ≠ ⊤) :
    (volume (Function.support f)).toReal =
      ∫ x in (0 : ℝ)..1, ((Function.support (intSlice f x)).ncard : ℝ) :=
  (lemH4_1_real hf hfin).2

end RealToIntReduction

section CommensurateRealTiling

/-- **Level proportionality for simultaneous integer-step real tilings**: if `0 < n`, `0 < m`,
and `f : ℝ → ℂ` simultaneously tiles `ℝ` along `nℤ` and `mℤ` at levels `p` and `q` (without
assuming `Integrable f` or nonnegativity), then `(p, q)` is proportional to `(m, n)`. -/
theorem thmA4_1 {f : ℝ → ℂ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p q : ℂ}
    (htile : SimultaneousTile f (n : ℝ) (m : ℝ) p q) :
    IsProportionalVec (p, q) ((m : ℂ), (n : ℂ)) := by
  obtain ⟨x, hx⟩ := (simultaneousTile_nat_iff_ae_simultaneousIntTile.mp htile).exists
  exact (propH2_1 hn hm hx).2.2.2

/-- **Sharp support-measure lower bound for simultaneous integer-step real tilings**: if `0 < n`,
`0 < m`, `(p, q) ≠ 0`, and `f : ℝ → ℂ` is measurable and simultaneously tiles `ℝ` along `nℤ` and
`mℤ` at levels `p` and `q`, then
`ENNReal.ofReal (n + m - Nat.gcd n m : ℝ) ≤ volume (Function.support f)`. -/
theorem thmA4_3 {f : ℝ → ℂ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p q : ℂ}
    (hpq : (p, q) ≠ 0) (hf : Measurable f)
    (htile : SimultaneousTile f (n : ℝ) (m : ℝ) p q) :
    ENNReal.ofReal (n + m - Nat.gcd n m : ℝ) ≤ volume (Function.support f) := by
  have hd_le : Nat.gcd n m ≤ n := Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)
  have hcast : ((n + m - Nat.gcd n m : ℝ)) = ((n + m - Nat.gcd n m : ℕ) : ℝ) := by
    rw [Nat.cast_sub (hd_le.trans (Nat.le_add_right n m)), Nat.cast_add]
  have hae : ∀ᵐ x ∂volume.restrict (Set.Ico (0 : ℝ) 1),
      (((n + m - Nat.gcd n m : ℕ) : ℝ≥0∞)) ≤
        ((Function.support (intSlice f x)).encard : ℝ≥0∞) := by
    filter_upwards [ae_restrict_of_ae (simultaneousTile_nat_iff_ae_simultaneousIntTile.mp htile)]
      with x hx
    exact ENat.toENNReal_mono (thmH3_1 hn hm hpq hx)
  rw [hcast, ENNReal.ofReal_natCast, lemH4_1 hf]
  calc
    ((n + m - Nat.gcd n m : ℕ) : ℝ≥0∞) =
        ∫⁻ _x in Set.Ico (0 : ℝ) 1, ((n + m - Nat.gcd n m : ℕ) : ℝ≥0∞) := by
      simp [Real.volume_Ico]
    _ ≤ ∫⁻ x in Set.Ico (0 : ℝ) 1, ((Function.support (intSlice f x)).encard : ℝ≥0∞) :=
      lintegral_mono_ae hae

/-- **Sharp minimal-support simultaneous integer-step real tiling**: for any `0 < n` and `0 < m`,
there exists a measurable pointwise nonnegative function `f : ℝ → ℂ` simultaneously tiling `ℝ`
along `nℤ` and `mℤ` at levels `m` and `n` whose support is the half-open interval
`[0, n + m - Nat.gcd n m)` of Lebesgue measure `n + m - Nat.gcd n m`. -/
theorem thmA4_2 {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∃ f : ℝ → ℂ,
      Measurable f ∧
        IsNonnegComplex f ∧
        SimultaneousTile f (n : ℝ) (m : ℝ) (m : ℂ) (n : ℂ) ∧
        Function.support f = Set.Ico (0 : ℝ) (n + m - Nat.gcd n m : ℝ) ∧
        volume (Function.support f) = ENNReal.ofReal (n + m - Nat.gcd n m : ℝ) := by
  let g : ℤ → ℂ := intBoxConv n m
  let f : ℝ → ℂ := fun x ↦ g ⌊x⌋
  have hfloor : Measurable (Int.floor : ℝ → ℤ) := by
    refine measurable_to_countable' fun k ↦ ?_
    have hpre : Int.floor ⁻¹' ({k} : Set ℤ) = Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
      ext x; simp
    rw [hpre]; exact measurableSet_Ico
  have hf_meas : Measurable f := (measurable_of_countable g).comp hfloor
  have hf_nn : IsNonnegComplex f := fun x ↦ intBoxConv_nonneg n m ⌊x⌋
  have hf_tile : SimultaneousTile f (n : ℝ) (m : ℝ) (m : ℂ) (n : ℂ) := by
    rw [simultaneousTile_nat_iff_ae_simultaneousIntTile]
    refine Eventually.of_forall fun x ↦ ?_
    have hslice : intSlice f x = fun t : ℤ ↦ g (t + ⌊x⌋) := by
      ext t; change g ⌊x + (t : ℝ)⌋ = g (t + ⌊x⌋); rw [Int.floor_add_intCast, add_comm]
    rw [hslice]; exact (simultaneousIntTile_intBoxConv hn hm).comp_add_right ⌊x⌋
  have hsupp : Function.support f = Set.Ico (0 : ℝ) (n + m - Nat.gcd n m : ℝ) := by
    have hg_supp := support_intBoxConv hn hm
    ext x
    change g ⌊x⌋ ≠ 0 ↔ 0 ≤ x ∧ x < (n : ℝ) + (m : ℝ) - (Nat.gcd n m : ℝ)
    rw [← Function.mem_support, hg_supp, Finset.coe_Ico, Set.mem_Ico, Int.floor_nonneg,
      Int.floor_lt]
    push_cast; rfl
  exact ⟨f, hf_meas, hf_nn, hf_tile, hsupp, by rw [hsupp, Real.volume_Ico, sub_zero]⟩

/-- Exact `IsLeast` attainment of `volume (Function.support f)` at
`ENNReal.ofReal (n + m - Nat.gcd n m : ℝ)` among all measurable functions `f : ℝ → ℂ`
simultaneously tiling `ℝ` along `nℤ` and `mℤ` with a nonzero level vector. -/
theorem isLeast_volume_support_simultaneousTile_nat {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    IsLeast
      {v : ℝ≥0∞ | ∃ (f : ℝ → ℂ) (p q : ℂ), (p, q) ≠ 0 ∧ Measurable f ∧
        SimultaneousTile f (n : ℝ) (m : ℝ) p q ∧ volume (Function.support f) = v}
      (ENNReal.ofReal (n + m - Nat.gcd n m : ℝ)) := by
  refine ⟨?_, fun _ ⟨f, p, q, hpq, hf_meas, htile, heq⟩ ↦ heq ▸ thmA4_3 hn hm hpq hf_meas htile⟩
  obtain ⟨f, hf_meas, -, hf_tile, -, hvol⟩ := thmA4_2 hn hm
  have hmn_ne : ((m : ℂ), (n : ℂ)) ≠ 0 := fun h ↦
    (Nat.cast_ne_zero.mpr hn.ne') (congrArg Prod.snd h)
  exact ⟨f, (m : ℂ), (n : ℂ), hmn_ne, hf_meas, hf_tile, hvol⟩

/-- Two positive real numbers `α, β > 0` have rational ratio `¬ Irrational (α / β)` if and only if
they are a common positive multiple `r * n`, `r * m` of coprime positive integers `n, m`. -/
theorem not_irrational_div_iff_exists_pos_coprime_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ¬ Irrational (α / β) ↔ ∃ (r : ℝ) (n m : ℕ),
      0 < r ∧ 0 < n ∧ 0 < m ∧ Nat.Coprime n m ∧ α = r * (n : ℝ) ∧ β = r * (m : ℝ) := by
  constructor
  · intro hrat
    obtain ⟨u, hu⟩ := exists_rat_of_not_irrational hrat
    have hnum_pos : 0 < u.num := Rat.num_pos.mpr (Rat.cast_pos.mp (hu ▸ div_pos hα hβ))
    let n : ℕ := u.num.natAbs; let m : ℕ := u.den; let r : ℝ := β / (m : ℝ)
    have hn_pos : 0 < n := Int.natAbs_pos.mpr hnum_pos.ne'
    have hm_pos : 0 < m := u.den_pos
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hnum_eq : (u.num : ℝ) = (n : ℝ) := by
      have : (n : ℤ) = u.num := Int.natAbs_of_nonneg hnum_pos.le; exact_mod_cast this.symm
    have hβ_eq : β = r * (m : ℝ) := (div_mul_cancel₀ β hm0).symm
    have hα_eq : α = r * (n : ℝ) := by
      have hu_cast : (u : ℝ) = (n : ℝ) / (m : ℝ) := by rw [Rat.cast_def, hnum_eq]
      calc
        α = (α / β) * β := (div_mul_cancel₀ α hβ.ne').symm
        _ = ((n : ℝ) / (m : ℝ)) * (r * (m : ℝ)) := by rw [hu, hu_cast, ← hβ_eq]
        _ = r * (n : ℝ) := by field_simp [hm0]
    exact ⟨r, n, m, div_pos hβ (Nat.cast_pos.mpr hm_pos), hn_pos, hm_pos, u.reduced, hα_eq, hβ_eq⟩
  · rintro ⟨r, n, m, hr, -, _, -, rfl, rfl⟩ hirr
    apply hirr.ne_rational (n : ℤ) (m : ℤ)
    rw [mul_div_mul_left (n : ℝ) (m : ℝ) hr.ne']; simp

/-- Rescaled level proportionality: if `0 < r`, `0 < n`, `0 < m`, and `f` simultaneously tiles `ℝ`
along `(r * n)ℤ` and `(r * m)ℤ` at levels `p` and `q`, then `(p, q)` is proportional to
`(r * m, r * n)`. -/
theorem thmA4_1_mul {f : ℝ → ℂ} {r : ℝ} {n m : ℕ} (hr : 0 < r) (hn : 0 < n) (hm : 0 < m)
    {p q : ℂ} (htile : SimultaneousTile f (r * (n : ℝ)) (r * (m : ℝ)) p q) :
    IsProportionalVec (p, q) (((r * (m : ℝ) : ℝ) : ℂ), ((r * (n : ℝ) : ℝ) : ℂ)) := by
  have h1 : TilesProgReal (fun y ↦ f (r * y)) (n : ℝ) p := by
    simpa [hr.ne'] using htile.1.comp_mul hr.ne'
  have h2 : TilesProgReal (fun y ↦ f (r * y)) (m : ℝ) q := by
    simpa [hr.ne'] using htile.2.comp_mul hr.ne'
  have hprop := thmA4_1 hn hm ⟨h1, h2⟩
  have hmn_ne : ((m : ℂ), (n : ℂ)) ≠ 0 := fun h ↦
    (Nat.cast_ne_zero.mpr hn.ne') (congrArg Prod.snd h)
  rw [isProportionalVec_iff_mul_eq hmn_ne] at hprop
  rw [isProportionalVec_real_pair_iff (mul_pos hr (Nat.cast_pos.mpr hn)).ne']
  push_cast; linear_combination (r : ℂ) * hprop

/-- Level proportionality for arbitrary rationally dependent positive steps `α, β > 0`: if
`¬ Irrational (α / β)` and `SimultaneousTile f α β p q`, then `(p, q)` is proportional to
`(β, α)`. -/
theorem thmA4_1_of_not_irrational_div {f : ℝ → ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hrat : ¬ Irrational (α / β)) {p q : ℂ} (htile : SimultaneousTile f α β p q) :
    IsProportionalVec (p, q) ((β : ℂ), (α : ℂ)) := by
  obtain ⟨r, n, m, hr, hn, hm, -, rfl, rfl⟩ :=
    (not_irrational_div_iff_exists_pos_coprime_mul hα hβ).mp hrat
  exact thmA4_1_mul hr hn hm htile

/-- Rescaled sharp support-measure lower bound: if `0 < r`, `0 < n`, `0 < m`, `(p, q) ≠ 0`, and
`f : ℝ → ℂ` is measurable and simultaneously tiles `ℝ` along `(r * n)ℤ` and `(r * m)ℤ`, then
`ENNReal.ofReal (r * (n + m - Nat.gcd n m : ℝ)) ≤ volume (Function.support f)`. -/
theorem thmA4_3_mul {f : ℝ → ℂ} {r : ℝ} {n m : ℕ} (hr : 0 < r) (hn : 0 < n) (hm : 0 < m)
    {p q : ℂ} (hpq : (p, q) ≠ 0) (hf : Measurable f)
    (htile : SimultaneousTile f (r * (n : ℝ)) (r * (m : ℝ)) p q) :
    ENNReal.ofReal (r * (n + m - Nat.gcd n m : ℝ)) ≤ volume (Function.support f) := by
  let f₁ : ℝ → ℂ := fun y ↦ f (r * y)
  have hf₁_meas : Measurable f₁ := hf.comp (measurable_const_mul r)
  have h1 : TilesProgReal f₁ (n : ℝ) p := by simpa [f₁, hr.ne'] using htile.1.comp_mul hr.ne'
  have h2 : TilesProgReal f₁ (m : ℝ) q := by simpa [f₁, hr.ne'] using htile.2.comp_mul hr.ne'
  have hlb := thmA4_3 hn hm hpq hf₁_meas ⟨h1, h2⟩
  have hsmul : r • Function.support f₁ = Function.support f := by
    ext x; simp only [mem_smul_set, smul_eq_mul, Function.mem_support, f₁]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy,
      fun hx ↦ ⟨r⁻¹ * x, by simpa [mul_inv_cancel_left₀ hr.ne'] using hx,
        mul_inv_cancel_left₀ hr.ne' x⟩⟩
  rw [← hsmul, Measure.addHaar_smul_of_nonneg volume hr.le, Module.finrank_self, pow_one,
    ENNReal.ofReal_mul hr.le]
  exact mul_le_mul_right hlb (ENNReal.ofReal r)

/-- Rescaled minimal-support simultaneous real tiling: for any `0 < r`, `0 < n`, and `0 < m`,
there exists a measurable nonnegative function `f : ℝ → ℂ` simultaneously tiling `ℝ` along
`(r * n)ℤ` and `(r * m)ℤ` at levels `r * m` and `r * n` whose support is the half-open interval
`[0, r * (n + m - Nat.gcd n m))`. -/
theorem thmA4_2_mul {r : ℝ} {n m : ℕ} (hr : 0 < r) (hn : 0 < n) (hm : 0 < m) :
    ∃ f : ℝ → ℂ, Measurable f ∧ IsNonnegComplex f ∧
      SimultaneousTile f (r * (n : ℝ)) (r * (m : ℝ))
        ((r * (m : ℝ) : ℝ) : ℂ) ((r * (n : ℝ) : ℝ) : ℂ) ∧
      Function.support f = Set.Ico (0 : ℝ) (r * (n + m - Nat.gcd n m : ℝ)) ∧
      volume (Function.support f) = ENNReal.ofReal (r * (n + m - Nat.gcd n m : ℝ)) := by
  obtain ⟨f₀, hf₀_meas, hf₀_nn, hf₀_tile, hf₀_supp, -⟩ := thmA4_2 hn hm
  let f : ℝ → ℂ := (r : ℂ) • fun x ↦ f₀ (r⁻¹ * x)
  have hf_meas : Measurable f := (hf₀_meas.comp (measurable_const_mul r⁻¹)).const_smul (r : ℂ)
  have hf_nn : IsNonnegComplex f := fun x ↦ by
    obtain ⟨hre, him⟩ := hf₀_nn (r⁻¹ * x)
    change 0 ≤ ((r : ℂ) * f₀ (r⁻¹ * x)).re ∧ ((r : ℂ) * f₀ (r⁻¹ * x)).im = 0
    rw [Complex.mul_re, Complex.mul_im]; simp [him, mul_nonneg hr.le hre]
  have hf_tile : SimultaneousTile f (r * (n : ℝ)) (r * (m : ℝ))
      ((r * (m : ℝ) : ℝ) : ℂ) ((r * (n : ℝ) : ℝ) : ℂ) := by
    simpa [f, Complex.ofReal_mul] using (hf₀_tile.comp_inv_mul hr).smul (r : ℂ)
  have hsupp : Function.support f = Set.Ico (0 : ℝ) (r * (n + m - Nat.gcd n m : ℝ)) := by
    ext x
    change (r : ℂ) * f₀ (r⁻¹ * x) ≠ 0 ↔ 0 ≤ x ∧ x < r * ((n : ℝ) + (m : ℝ) - (Nat.gcd n m : ℝ))
    rw [mul_ne_zero_iff, and_iff_right (Complex.ofReal_ne_zero.mpr hr.ne'), ← Function.mem_support,
      hf₀_supp, Set.mem_Ico]
    refine ⟨fun ⟨h0, hlt⟩ ↦ ⟨by nlinarith [inv_pos.mpr hr], ?_⟩,
      fun ⟨h0, hlt⟩ ↦ ⟨mul_nonneg (inv_nonneg.mpr hr.le) h0, ?_⟩⟩
    · have hmul := mul_lt_mul_of_pos_left hlt hr; rwa [mul_inv_cancel_left₀ hr.ne'] at hmul
    · have hmul := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hr)
      rwa [inv_mul_cancel_left₀ hr.ne'] at hmul
  exact ⟨f, hf_meas, hf_nn, hf_tile, hsupp, by rw [hsupp, Real.volume_Ico, sub_zero]⟩

end CommensurateRealTiling

section Witnesses

/-- Positive witness for `intSlice` and `TilesInt`: for any `x ∈ [0, 1)`, the integer slice of
`(Ico 0 1).indicator 1` at `x` tiles `ℤ` along `1ℤ` at level `1`. -/
theorem tilesInt_intSlice_indicator_Ico_zero_one {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    TilesInt (intSlice ((Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) x)
      (AddSubgroup.zmultiples (1 : ℤ) : Set ℤ) 1 := by
  have hslice_eq : intSlice ((Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) x =
      fun t : ℤ ↦ if t = 0 then (1 : ℂ) else 0 := by
    ext t; rw [intSlice_apply]
    split_ifs with ht
    · subst ht; simp [indicator_of_mem hx]
    · refine indicator_of_notMem (fun hmem ↦ ?_) _
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · have hle : (t : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        linarith [hx.2, hmem.1]
      · have hge : (1 : ℝ) ≤ t := by exact_mod_cast Int.add_one_le_of_lt hgt
        linarith [hx.1, hmem.2]
  rw [hslice_eq]; exact tilesInt_single_zero

/-- Negative witness for `intSlice` and `TilesInt`: the integer slice of the zero function at `0`
does not tile `ℤ` along `1ℤ` at level `1`. -/
theorem not_tilesInt_intSlice_zero :
    ¬ TilesInt (intSlice 0 0) (AddSubgroup.zmultiples (1 : ℤ) : Set ℤ) 1 := by
  have h0 : intSlice 0 0 = 0 := by ext t; simp
  rw [h0]; exact not_tilesInt_zero_one

/-- Concrete non-vacuity witness for `intBoxConv`: on `(n, m) = (4, 6)` (`gcd = 2`),
`intBoxConv 4 6` simultaneously tiles `ℤ` along `4ℤ` and `6ℤ` at levels `6` and `4` with exact
support `{0, 1, ..., 7}` of cardinality `8`, while vanishing at `-1` and `8`. -/
theorem intBoxConv_four_six_witness :
    SimultaneousIntTile (intBoxConv 4 6) 4 6 6 4 ∧
      (Function.support (intBoxConv 4 6)).ncard = 8 ∧
      intBoxConv 4 6 0 ≠ 0 ∧ intBoxConv 4 6 (-1) = 0 ∧ intBoxConv 4 6 8 = 0 := by
  have hsupp : Function.support (intBoxConv 4 6) =
      ((Finset.Ico (0 : ℤ) 8 : Finset ℤ) : Set ℤ) := by
    simpa using support_intBoxConv (by decide : 0 < 4) (by decide : 0 < 6)
  have hncard : (Function.support (intBoxConv 4 6)).ncard = 8 := by
    rw [hsupp, Set.ncard_coe_finset]; decide
  have h0 : (0 : ℤ) ∈ Function.support (intBoxConv 4 6) := by rw [hsupp]; decide
  have hm1 : (-1 : ℤ) ∉ Function.support (intBoxConv 4 6) := by rw [hsupp]; decide
  have h8_out : (8 : ℤ) ∉ Function.support (intBoxConv 4 6) := by rw [hsupp]; decide
  exact ⟨simultaneousIntTile_intBoxConv (by decide) (by decide), hncard, h0,
    Function.notMem_support.mp hm1, Function.notMem_support.mp h8_out⟩

end Witnesses

end Papers.arxiv_2211_16058
end
