module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, Max Zeuner, "Pre-measure
   spaces and pre-integration spaces in predicative Bishop-Cheng measure theory",
   arXiv:2207.08684v4, https://arxiv.org/abs/2207.08684, DOI:
   https://doi.org/10.46298/lmcs-20(4:2)2024. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08684.PreIntegration

import Mathlib.Algebra.BigOperators.Fin

/-!
# Canonically Integrable Functions: Core Construction and Basic Pre-Integration Lemmas

This module formalizes the foundational portion of Section 10 of Petrakis and Zeuner,
*Pre-measure spaces and pre-integration spaces in predicative Bishop-Cheng measure theory*:
positive natural indexing equivalences and tail/block infinite-sum helpers, the basic integral
monotonicity and continuity lemmas on a pre-integration space (Lemma 10.1), and the space of
canonical representations `CanonRep L` with its canonical domains `canonDom`, partial functions
`canonPartialFun`, partial function set `canonPartialFunFamily`, and canonical embedding
`canonEmbed` (Definition 10.2).

## Main declarations

- `Papers.arxiv_2207_08684.BishopMeasure.natEquivPNat`,
  `Papers.arxiv_2207_08684.BishopMeasure.pnatShift`,
  `Papers.arxiv_2207_08684.BishopMeasure.pnatSumEquiv`,
  `Papers.arxiv_2207_08684.BishopMeasure.pnatProdFin3Equiv`,
  `Papers.arxiv_2207_08684.BishopMeasure.finSum`
- `Papers.arxiv_2207_08684.BishopMeasure.integral_nonneg_of_isNonneg`,
  `Papers.arxiv_2207_08684.BishopMeasure.integral_le_of_le`,
  `Papers.arxiv_2207_08684.BishopMeasure.abs_integral_le_integral_abs`,
  `Papers.arxiv_2207_08684.BishopMeasure.exists_pos_hasSum_of_integral_add_pos`
- `Papers.arxiv_2207_08684.BishopMeasure.CanonRep`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonDom`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonDomElt`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonDomMk`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonPartialFun`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonPartialFun_isSE`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonRawFamily`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonSetoid`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonPartialFunFamily`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonPartialFunFamily_isStronglyExtensional`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonPartialFunFamily_isPartialFunSet`
- `Papers.arxiv_2207_08684.BishopMeasure.canonEmbed`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonPartialFun_canonEmbed_equiv`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonEmbed_equiv_iff`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonEmbed_congr`

## Source correspondence

`PetrakisZeuner.tex` (Section 10, lines 2855–2942):
- Lemma 10.1 (lines 2886–2898):
  - `(i)`: `exists_pos_hasSum_of_integral_add_pos`
  - `(ii)`: `integral_nonneg_of_isNonneg`
  - `(iii)`: `abs_integral_le_integral_abs`
  - `(iv)`: `integral_le_of_le`
- Definition 10.2 (lines 2916–2942): `CanonRep`, `canonDom`, `canonPartialFun`,
  `canonPartialFun_isSE`, `canonSetoid`, `canonPartialFunFamily`, `canonEmbed`,
  `canonPartialFun_canonEmbed_equiv`, `canonEmbed_equiv_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08684.BishopMeasure

open scoped Papers.arxiv_2207_08684.BishopMeasure

universe uᵢ u v

/-! ### 1. Positive Natural Equivalences and Infinite-Sum Helpers -/

section PNatEquiv

/-- The canonical equivalence `ℕ ≃ ℕ+` sending `n` to `n + 1`. -/
@[expose] def natEquivPNat : ℕ ≃ ℕ+ := Equiv.pnatEquivNat.symm

@[simp] lemma natEquivPNat_apply (n : ℕ) : natEquivPNat n = Nat.succPNat n := rfl
@[simp] lemma natEquivPNat_symm_apply (m : ℕ+) : natEquivPNat.symm m = PNat.natPred m := rfl
lemma natEquivPNat_zero : natEquivPNat 0 = 1 := rfl

/-- Coercion of `natEquivPNat n` to `ℕ` equals `n + 1`. -/
lemma pnat_coe_natEquivPNat (n : ℕ) : (natEquivPNat n : ℕ) = n + 1 := Nat.succPNat_coe n

private lemma pnat_coe_add_one (k : ℕ+) : ((k + 1 : ℕ+) : ℕ) = (k : ℕ) + 1 := by
  rw [PNat.add_coe, PNat.one_coe]

/-- For every `k : ℕ+`, `k + 1 ≠ 1`. -/
lemma pnat_add_one_ne_one (k : ℕ+) : k + 1 ≠ 1 := by
  intro h; have hc := congrArg (fun n : ℕ+ ↦ (n : ℕ)) h
  rw [pnat_coe_add_one, PNat.one_coe] at hc; have := k.pos; omega

/-- Shift a positive natural number `m` up by `N : ℕ`. -/
@[expose] def pnatShift (N : ℕ) (m : ℕ+) : ℕ+ := Nat.succPNat (N + m.natPred)

/-- Coercion of `pnatShift N m` to `ℕ` equals `N + (m : ℕ)`. -/
lemma pnatShift_coe (N : ℕ) (m : ℕ+) : (pnatShift N m : ℕ) = N + (m : ℕ) := by
  have hm := m.pos; dsimp only [pnatShift]; rw [Nat.succPNat_coe, PNat.natPred]; omega

private lemma pnatShift_eq_natEquivPNat (N n : ℕ) :
    pnatShift N (natEquivPNat n) = natEquivPNat (n + N) :=
  PNat.coe_inj.mp (by rw [pnatShift_coe, pnat_coe_natEquivPNat, pnat_coe_natEquivPNat]; omega)

private def pnatDiff (m N : ℕ+) : ℕ+ := Nat.succPNat ((m : ℕ) - (N : ℕ) - 1)
private lemma pnatShift_pnatDiff {m N : ℕ+} (h : (N : ℕ) < (m : ℕ)) :
    pnatShift N (pnatDiff m N) = m :=
  PNat.coe_inj.mp (by rw [pnatShift_coe, pnatDiff, Nat.succPNat_coe]; omega)
private lemma pnatDiff_pnatShift (N m : ℕ+) : pnatDiff (pnatShift N m) N = m :=
  PNat.coe_inj.mp (by have hm := m.pos; rw [pnatDiff, Nat.succPNat_coe, pnatShift_coe]; omega)

/-- Equivalence `ℕ+ ⊕ ℕ+ ≃ ℕ+` interleaving two `ℕ+`-indexed sequences. -/
@[expose] def pnatSumEquiv : ℕ+ ⊕ ℕ+ ≃ ℕ+ where
  toFun
    | Sum.inl k => ⟨2 * (k : ℕ) - 1, by have hk := k.pos; omega⟩
    | Sum.inr k => ⟨2 * (k : ℕ), by have hk := k.pos; omega⟩
  invFun m :=
    if h : (m : ℕ) % 2 = 1 then Sum.inl ⟨((m : ℕ) + 1) / 2, by have hm := m.pos; omega⟩
    else Sum.inr ⟨(m : ℕ) / 2, by have hm := m.pos; omega⟩
  left_inv x := by
    cases x with
    | inl k =>
      have hk := k.pos; have hm : (2 * (k : ℕ) - 1) % 2 = 1 := by omega
      simp only [PNat.mk_coe, hm, ↓reduceDIte]
      exact congrArg Sum.inl (PNat.coe_inj.mp (by rw [PNat.mk_coe]; omega))
    | inr k =>
      have hk := k.pos; have hm : (2 * (k : ℕ)) % 2 = 0 := by omega
      simp only [PNat.mk_coe, hm, zero_ne_one, ↓reduceDIte]
      exact congrArg Sum.inr (PNat.coe_inj.mp (by rw [PNat.mk_coe]; omega))
  right_inv m := by
    have hm := m.pos; by_cases h : (m : ℕ) % 2 = 1 <;>
      · simp only [h, ↓reduceDIte]; exact PNat.coe_inj.mp (by simp; omega)

/-- Equivalence `ℕ+ × Fin 3 ≃ ℕ+` indexing 3-term blocks. -/
@[expose] def pnatProdFin3Equiv : ℕ+ × Fin 3 ≃ ℕ+ where
  toFun p := ⟨3 * ((p.1 : ℕ) - 1) + p.2.1 + 1, by omega⟩
  invFun m :=
    (⟨((m : ℕ) - 1) / 3 + 1, Nat.succ_pos _⟩, ⟨((m : ℕ) - 1) % 3, Nat.mod_lt _ (by omega)⟩)
  left_inv p := by
    rcases p with ⟨k, r⟩; have hk := k.pos; have hr := r.isLt
    exact Prod.ext (PNat.coe_inj.mp (by simp; omega)) (Fin.ext (by simp))
  right_inv m := by have hm := m.pos; exact PNat.coe_inj.mp (by simp; omega)

/-- Shifted `HasSum` equivalence for `g ∘ pnatShift N` on `ℕ+`. -/
lemma pnat_hasSum_shift_iff (N : ℕ) {g : ℕ+ → ℝ} {s : ℝ} :
    HasSum (fun m : ℕ+ ↦ g (pnatShift N m))
      (s - ∑ j ∈ Finset.range N, g (natEquivPNat j)) ↔ HasSum g s := by
  rw [← natEquivPNat.hasSum_iff, ← natEquivPNat.hasSum_iff]
  have hfun : ((fun m : ℕ+ ↦ g (pnatShift N m)) ∘ ⇑natEquivPNat) =
      fun n : ℕ ↦ g (natEquivPNat (n + N)) := by
    funext n; exact congrArg g (pnatShift_eq_natEquivPNat N n)
  rw [hfun]; exact hasSum_nat_add_iff' N

/-- Shifted `Summable` equivalence for `g ∘ pnatShift N` on `ℕ+`. -/
lemma pnat_summable_shift_iff (N : ℕ) (g : ℕ+ → ℝ) :
    Summable (fun m : ℕ+ ↦ g (pnatShift N m)) ↔ Summable g :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨s + ∑ j ∈ Finset.range N, g (natEquivPNat j),
    (pnat_hasSum_shift_iff N).mp (by simpa only [add_sub_cancel_right] using hs)⟩,
   fun ⟨s, hs⟩ ↦ ⟨_, (pnat_hasSum_shift_iff N).mpr hs⟩⟩

/-- Tail sums `∑' m, g (pnatShift N m)` tend to `0` as `N → ∞`. -/
lemma pnat_tendsto_shift (g : ℕ+ → ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ ∑' m : ℕ+, g (pnatShift N m)) Filter.atTop (nhds 0) := by
  have hfun : (fun N : ℕ ↦ ∑' m : ℕ+, g (pnatShift N m)) =
      fun N : ℕ ↦ ∑' n : ℕ, g (natEquivPNat (n + N)) := by
    funext N; rw [← natEquivPNat.tsum_eq]
    exact tsum_congr fun n ↦ congrArg g (pnatShift_eq_natEquivPNat N n)
  rw [hfun]; exact tendsto_sum_nat_add (fun n : ℕ ↦ g (natEquivPNat n))

/-- Partial sums over `Finset.range (K : ℕ)` converge to `∑' m : ℕ+, g m`. -/
lemma pnat_tendsto_sum_range {g : ℕ+ → ℝ} (hg : Summable g) :
    Filter.Tendsto (fun K : ℕ+ ↦ ∑ j ∈ Finset.range (K : ℕ), g (natEquivPNat j))
      Filter.atTop (nhds (∑' m : ℕ+, g m)) := by
  have hnat : Filter.Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, g (natEquivPNat j))
      Filter.atTop (nhds (∑' m : ℕ+, g m)) := by
    rw [← natEquivPNat.tsum_eq]; exact (natEquivPNat.summable_iff.mpr hg).hasSum.tendsto_sum_nat
  exact hnat.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦
    ⟨Nat.succPNat b, fun K (hK : (Nat.succPNat b : ℕ) ≤ (K : ℕ)) ↦ by
      rw [Nat.succPNat_coe] at hK; omega⟩)

private lemma hasSum_prod_fin3 {f : ℕ+ × Fin 3 → ℝ} {s : Fin 3 → ℝ}
    (hs : ∀ r : Fin 3, HasSum (fun k : ℕ+ ↦ f (k, r)) (s r)) : HasSum f (∑ r : Fin 3, s r) := by
  have hcol : ∀ r : Fin 3,
      HasSum (fun p : ℕ+ × Fin 3 ↦ if p.2 = r then f (p.1, r) else 0) (s r) := fun r ↦ by
    have hinj : Function.Injective (fun k : ℕ+ ↦ (k, r)) := fun _ _ h ↦ (Prod.mk.inj h).1
    refine (hinj.hasSum_iff ?_).mp ((hs r).congr_fun fun k ↦ by simp)
    intro p hp; by_cases h : p.2 = r
    · exact False.elim (hp ⟨p.1, Prod.ext rfl h.symm⟩)
    · simp [h]
  exact (hasSum_sum (s := Finset.univ) fun r _ ↦ hcol r).congr_fun fun p ↦ by simp

/-- Summability on `ℕ+ × Fin 3` is equivalent to summability along each of the 3 columns. -/
lemma summable_prod_fin3_iff {f : ℕ+ × Fin 3 → ℝ} :
    Summable f ↔ ∀ r : Fin 3, Summable fun k : ℕ+ ↦ f (k, r) :=
  ⟨fun h r ↦ h.comp_injective (i := fun k : ℕ+ ↦ (k, r)) fun _ _ heq ↦ (Prod.mk.inj heq).1,
   fun h ↦ ⟨_, hasSum_prod_fin3 fun r ↦ (h r).hasSum⟩⟩

private lemma tsum_prod_fin3 {f : ℕ+ × Fin 3 → ℝ} (hf : Summable f) :
    ∑' p : ℕ+ × Fin 3, f p = ∑' k : ℕ+, (f (k, 0) + f (k, 1) + f (k, 2)) := by
  have hc : ∀ r : Fin 3, Summable fun k : ℕ+ ↦ f (k, r) := summable_prod_fin3_iff.mp hf
  have h1 := (hasSum_prod_fin3 fun r ↦ (hc r).hasSum).tsum_eq
  rw [h1, Fin.sum_univ_three, ← (hc 0).tsum_add (hc 1), ← ((hc 0).add (hc 1)).tsum_add (hc 2)]

/-- Telescoping convergence criterion for 3-term block sums indexed by `pnatProdFin3Equiv`. -/
lemma tendsto_of_block3_telescope {h : ℕ+ → ℝ} (hh : Summable h) {u : ℕ+ → ℝ}
    (h1 : h (pnatProdFin3Equiv (1, 0)) + h (pnatProdFin3Equiv (1, 1)) +
      h (pnatProdFin3Equiv (1, 2)) = u 1)
    (hsucc : ∀ k : ℕ+, h (pnatProdFin3Equiv (k + 1, 0)) + h (pnatProdFin3Equiv (k + 1, 1)) +
      h (pnatProdFin3Equiv (k + 1, 2)) = u (k + 1) - u k) :
    Filter.Tendsto u Filter.atTop (nhds (∑' m : ℕ+, h m)) := by
  let b : ℕ+ → ℝ := fun k ↦
    h (pnatProdFin3Equiv (k, 0)) + h (pnatProdFin3Equiv (k, 1)) + h (pnatProdFin3Equiv (k, 2))
  have hh' : Summable (fun p : ℕ+ × Fin 3 ↦ h (pnatProdFin3Equiv p)) :=
    pnatProdFin3Equiv.summable_iff.mpr hh
  have hcol := summable_prod_fin3_iff.mp hh'
  have hb : Summable b := ((hcol 0).add (hcol 1)).add (hcol 2)
  have hsum : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), b (natEquivPNat j) = u (natEquivPNat n) := by
    intro n; induction n with
    | zero => rw [Finset.sum_range_one, natEquivPNat_zero]; simpa [b] using h1
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hnext : natEquivPNat n + 1 = natEquivPNat (n + 1) :=
        PNat.coe_inj.mp (by rw [pnat_coe_add_one, pnat_coe_natEquivPNat, pnat_coe_natEquivPNat])
      have hs := hsucc (natEquivPNat n); rw [hnext] at hs
      have hstep :
          b (natEquivPNat (n + 1)) = u (natEquivPNat (n + 1)) - u (natEquivPNat n) := by
        simpa [b] using hs
      linarith
  have hK : ∀ K : ℕ+, ∑ j ∈ Finset.range (K : ℕ), b (natEquivPNat j) = u K := fun K ↦ by
    have hK1 : (K : ℕ) - 1 + 1 = (K : ℕ) := Nat.sub_add_cancel K.pos
    have hKe : natEquivPNat ((K : ℕ) - 1) = K :=
      PNat.coe_inj.mp (by rw [pnat_coe_natEquivPNat, hK1])
    have h := hsum ((K : ℕ) - 1); rwa [hK1, hKe] at h
  have htsum : ∑' m : ℕ+, h m = ∑' k : ℕ+, b k := by
    rw [← pnatProdFin3Equiv.tsum_eq h]; exact tsum_prod_fin3 hh'
  rw [htsum]; exact (pnat_tendsto_sum_range hb).congr hK

/-- Summability on `ℕ+ ⊕ ℕ+` is equivalent to summability on both summands. -/
lemma summable_pnatSum_iff {f : ℕ+ ⊕ ℕ+ → ℝ} :
    Summable f ↔
      Summable (fun k : ℕ+ ↦ f (Sum.inl k)) ∧ Summable (fun k : ℕ+ ↦ f (Sum.inr k)) :=
  ⟨fun h ↦ ⟨h.comp_injective Sum.inl_injective, h.comp_injective Sum.inr_injective⟩,
   fun h ↦ ⟨_, h.1.hasSum.sum h.2.hasSum⟩⟩

/-- Splitting a `tsum` over `ℕ+` along `pnatSumEquiv`. -/
lemma pnatSumEquiv_tsum_split (f : ℕ+ → ℝ)
    (hl : Summable fun k : ℕ+ ↦ f (pnatSumEquiv (Sum.inl k)))
    (hr : Summable fun k : ℕ+ ↦ f (pnatSumEquiv (Sum.inr k))) :
    ∑' m : ℕ+, f m =
      (∑' k : ℕ+, f (pnatSumEquiv (Sum.inl k))) +
        ∑' k : ℕ+, f (pnatSumEquiv (Sum.inr k)) := by
  rw [← pnatSumEquiv.tsum_eq f]
  have h : (fun z : ℕ+ ⊕ ℕ+ ↦ f (pnatSumEquiv z)) = Sum.elim
      (fun k ↦ f (pnatSumEquiv (Sum.inl k))) (fun k ↦ f (pnatSumEquiv (Sum.inr k))) := by
    funext z; cases z <;> rfl
  rw [h, (hl.hasSum.sum hr.hasSum).tsum_eq]

/-- Splitting a `tsum` over `ℕ+` at index `N : ℕ` into prefix sum plus shifted tail. -/
lemma pnat_tsum_shift_N {g : ℕ+ → ℝ} (N : ℕ) (hg : Summable g) :
    ∑' n : ℕ+, g n =
      (∑ k ∈ Finset.range N, g (natEquivPNat k)) + ∑' m : ℕ+, g (pnatShift N m) := by
  linarith [((pnat_hasSum_shift_iff N).mpr hg.hasSum).tsum_eq]

/-- Splitting a `tsum` over `ℕ+` into its first term `g 1` plus the shifted tail `g (m + 1)`. -/
lemma pnat_tsum_shift_one {g : ℕ+ → ℝ} (hg : Summable g) :
    ∑' n : ℕ+, g n = g 1 + ∑' m : ℕ+, g (m + 1) := by
  have h := pnat_tsum_shift_N 1 hg
  rw [Finset.sum_range_one, natEquivPNat_zero] at h
  have hs : ∀ m : ℕ+, pnatShift 1 m = m + 1 := fun m ↦
    PNat.coe_inj.mp (by rw [pnatShift_coe, pnat_coe_add_one]; omega)
  simpa only [hs] using h

/-- Grouping a `tsum` over `ℕ+` into 3-term blocks via `pnatProdFin3Equiv`. -/
lemma pnatProdFin3Equiv_tsum {f : ℕ+ → ℝ} (hf : Summable f) :
    ∑' m : ℕ+, f m = ∑' k : ℕ+,
      (f (pnatProdFin3Equiv (k, 0)) + f (pnatProdFin3Equiv (k, 1)) +
        f (pnatProdFin3Equiv (k, 2))) := by
  rw [← pnatProdFin3Equiv.tsum_eq f]
  exact tsum_prod_fin3 (pnatProdFin3Equiv.summable_iff.mpr hf)

end PNatEquiv

/-! ### 2. Basic Pre-Integration Lemmas (Lemma 10.1) -/

section PreIntegrationLemmas
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

/-- Transport an element of `(L.family.domFamily.subset i).Carrier` along `i = j`. -/
@[expose] def domCast (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i j : I} (h : i = j)
    (a : (L.family.domFamily.subset i).Carrier) : (L.family.domFamily.subset j).Carrier := h ▸ a

/-- Transporting along `i = j` preserves the underlying `toFun` image in `X`. -/
lemma domCast_toFun (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i j : I} (h : i = j)
    (a : (L.family.domFamily.subset i).Carrier) :
    (L.family.domFamily.subset j).toFun (domCast L h a) =
      (L.family.domFamily.subset i).toFun a := by subst h; rfl

/-- Transporting along `i = j` preserves `L.family.apply`. -/
lemma domCast_apply (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i j : I} (h : i = j)
    (a : (L.family.domFamily.subset i).Carrier) :
    L.family.apply j (domCast L h a) = L.family.apply i a := by subst h; rfl

/-- Extract the `n`-th component of an `interiorInter` element. -/
@[expose] def interElt (L : PreIntegrationSpace.{uᵢ, u, v} X I) {κ : ℕ+ → I}
    (Φ : ((L.family.subseq κ).domFamily.interiorInter 1).Carrier) (n : ℕ+) :
    (L.family.domFamily.subset (κ n)).Carrier := Φ.1 n

/-- Forward point witness for `L.smulOp a i`. -/
lemma exists_smulOp_pt (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ) {i : I}
    (u : (L.family.domFamily.subset i).Carrier) :
    ∃ v : (L.family.domFamily.subset (L.smulOp a i)).Carrier,
      (L.family.domFamily.subset (L.smulOp a i)).toFun v ≈ (L.family.domFamily.subset i).toFun u ∧
      L.family.apply (L.smulOp a i) v = a * L.family.apply i u :=
  exists_eq_of_le (L.pis1_fun i a).1 u

/-- Backward point witness for `L.smulOp a i`. -/
lemma exists_of_smulOp_pt (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ) {i : I}
    (v : (L.family.domFamily.subset (L.smulOp a i)).Carrier) :
    ∃ u : (L.family.domFamily.subset i).Carrier,
      (L.family.domFamily.subset i).toFun u ≈ (L.family.domFamily.subset (L.smulOp a i)).toFun v ∧
      L.family.apply (L.smulOp a i) v = a * L.family.apply i u := by
  obtain ⟨u, hu, hval⟩ := exists_eq_of_le (L.pis1_fun i a).2 v; exact ⟨u, hu, hval.symm⟩

/-- Forward point witness for `L.addOp i j`. -/
lemma exists_addOp_pt (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i j : I}
    (u : (L.family.domFamily.subset i).Carrier) (v : (L.family.domFamily.subset j).Carrier)
    (huv : (L.family.domFamily.subset i).toFun u ≈ (L.family.domFamily.subset j).toFun v) :
    ∃ w : (L.family.domFamily.subset (L.addOp i j)).Carrier,
      (L.family.domFamily.subset (L.addOp i j)).toFun w ≈ (L.family.domFamily.subset i).toFun u ∧
      L.family.apply (L.addOp i j) w = L.family.apply i u + L.family.apply j v :=
  exists_eq_of_le (L.pis2_fun i j).1
    (⟨(u, v), huv⟩ : (pAdd (L.family.partialFun i) (L.family.partialFun j)).dom.Carrier)

/-- Backward point witness for `L.addOp i j`. -/
lemma exists_of_addOp_pt (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i j : I}
    (w : (L.family.domFamily.subset (L.addOp i j)).Carrier) :
    ∃ (u : (L.family.domFamily.subset i).Carrier) (v : (L.family.domFamily.subset j).Carrier),
      (L.family.domFamily.subset i).toFun u ≈ (L.family.domFamily.subset (L.addOp i j)).toFun w ∧
      (L.family.domFamily.subset j).toFun v ≈ (L.family.domFamily.subset (L.addOp i j)).toFun w ∧
      L.family.apply (L.addOp i j) w = L.family.apply i u + L.family.apply j v := by
  obtain ⟨p, hp, hval⟩ := exists_eq_of_le (L.pis2_fun i j).2 w
  exact ⟨p.1.1, p.1.2, hp, Setoid.trans (Setoid.symm p.2) hp, hval.symm⟩

/-- Forward point witness for `L.absOp i`. -/
lemma exists_absOp_pt (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i : I}
    (u : (L.family.domFamily.subset i).Carrier) :
    ∃ v : (L.family.domFamily.subset (L.absOp i)).Carrier,
      (L.family.domFamily.subset (L.absOp i)).toFun v ≈ (L.family.domFamily.subset i).toFun u ∧
      L.family.apply (L.absOp i) v = |L.family.apply i u| := exists_eq_of_le (L.pis3 i).1 u

/-- Backward point witness for `L.absOp i`. -/
lemma exists_of_absOp_pt (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i : I}
    (v : (L.family.domFamily.subset (L.absOp i)).Carrier) :
    ∃ u : (L.family.domFamily.subset i).Carrier,
      (L.family.domFamily.subset i).toFun u ≈ (L.family.domFamily.subset (L.absOp i)).toFun v ∧
      L.family.apply (L.absOp i) v = |L.family.apply i u| := by
  obtain ⟨u, hu, hval⟩ := exists_eq_of_le (L.pis3 i).2 v; exact ⟨u, hu, hval.symm⟩

/-- Forward point witness for `L.cutOneOp i`. -/
lemma exists_cutOneOp_pt (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i : I}
    (u : (L.family.domFamily.subset i).Carrier) :
    ∃ v : (L.family.domFamily.subset (L.cutOneOp i)).Carrier,
      (L.family.domFamily.subset (L.cutOneOp i)).toFun v ≈ (L.family.domFamily.subset i).toFun u ∧
      L.family.apply (L.cutOneOp i) v = min (L.family.apply i u) 1 :=
  exists_eq_of_le (L.pis4 i).1
    (⟨(u, (L.family.domFamily.subset i).toFun u), Setoid.refl _⟩ :
      (pMinConst (L.family.partialFun i) 1).dom.Carrier)

/-- Backward point witness for `L.cutOneOp i`. -/
lemma exists_of_cutOneOp_pt (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i : I}
    (v : (L.family.domFamily.subset (L.cutOneOp i)).Carrier) :
    ∃ u : (L.family.domFamily.subset i).Carrier,
      (L.family.domFamily.subset i).toFun u ≈ (L.family.domFamily.subset (L.cutOneOp i)).toFun v ∧
      L.family.apply (L.cutOneOp i) v = min (L.family.apply i u) 1 := by
  obtain ⟨p, hp, hval⟩ := exists_eq_of_le (L.pis4 i).2 v; exact ⟨p.1.1, hp, hval.symm⟩

/-- Forward point witness for `L.subOp i j`. -/
lemma exists_subOp_pt (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i j : I}
    (u : (L.family.domFamily.subset i).Carrier) (v : (L.family.domFamily.subset j).Carrier)
    (huv : (L.family.domFamily.subset i).toFun u ≈ (L.family.domFamily.subset j).toFun v) :
    ∃ w : (L.family.domFamily.subset (L.subOp i j)).Carrier,
      (L.family.domFamily.subset (L.subOp i j)).toFun w ≈ (L.family.domFamily.subset i).toFun u ∧
      L.family.apply (L.subOp i j) w = L.family.apply i u - L.family.apply j v := by
  let p : (pSub (L.partialFun i) (L.partialFun j)).dom.Carrier := ⟨(u, v), huv⟩
  obtain ⟨w, hw, hval⟩ := exists_eq_of_le (L.pis_sub_fun i j).1 p
  rw [pSub_toFun] at hval; exact ⟨w, hw, hval⟩

/-- Backward point witness for `L.subOp i j`. -/
lemma exists_of_subOp_pt (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i j : I}
    (w : (L.family.domFamily.subset (L.subOp i j)).Carrier) :
    ∃ (u : (L.family.domFamily.subset i).Carrier) (v : (L.family.domFamily.subset j).Carrier),
      (L.family.domFamily.subset i).toFun u ≈ (L.family.domFamily.subset (L.subOp i j)).toFun w ∧
      (L.family.domFamily.subset j).toFun v ≈ (L.family.domFamily.subset (L.subOp i j)).toFun w ∧
      L.family.apply (L.subOp i j) w = L.family.apply i u - L.family.apply j v := by
  obtain ⟨p, hp, hval⟩ := exists_eq_of_le (L.pis_sub_fun i j).2 w
  rw [pSub_toFun] at hval; exact ⟨p.1.1, p.1.2, hp, Setoid.trans (Setoid.symm p.2) hp, hval.symm⟩

/-- Absolute homogeneity of `L.integral ∘ L.absOp` under `L.smulOp`. -/
lemma integral_absOp_smulOp (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ) (i : I) :
    L.integral (L.absOp (L.smulOp a i)) = |a| * L.integral (L.absOp i) := by
  have heq : PartialFun.Equiv (L.family.partialFun (L.absOp (L.smulOp a i)))
      (L.family.partialFun (L.smulOp |a| (L.absOp i))) :=
    PartialFun.equiv_trans (PartialFun.equiv_symm (L.pis3 (L.smulOp a i)))
      (PartialFun.equiv_trans (pAbs_congr (PartialFun.equiv_symm (L.pis1_fun i a)))
        (PartialFun.equiv_trans (pAbs_smul a (L.family.partialFun i))
          (PartialFun.equiv_trans (pSmul_congr |a| (L.pis3 i)) (L.pis1_fun (L.absOp i) |a|))))
  rw [L.integral_congr (L.isSet.inj_equiv heq), L.pis1_int]

/-- The finite partial sum `α 1 + α 2 + ... + α K` in `I` formed via `L.addOp`. -/
@[expose] def finSum (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : ℕ+ → I) (K : ℕ+) : I :=
  Nat.rec (α 1) (fun n acc ↦ L.addOp acc (α (natEquivPNat (n + 1)))) ((K : ℕ) - 1)

@[simp] lemma finSum_one (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : ℕ+ → I) :
    finSum L α 1 = α 1 := rfl

@[simp] lemma finSum_add_one (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : ℕ+ → I) (k : ℕ+) :
    finSum L α (k + 1) = L.addOp (finSum L α k) (α (k + 1)) := by
  have hk : (k : ℕ) - 1 + 1 = (k : ℕ) := Nat.sub_add_cancel k.pos
  have h1 : ((k + 1 : ℕ+) : ℕ) - 1 = ((k : ℕ) - 1) + 1 := by rw [pnat_coe_add_one]; omega
  have h2 : natEquivPNat ((k : ℕ) - 1 + 1) = k + 1 :=
    PNat.coe_inj.mp (by rw [pnat_coe_natEquivPNat, pnat_coe_add_one, hk])
  change Nat.rec (α 1) (fun n acc ↦ L.addOp acc (α (natEquivPNat (n + 1))))
      (((k + 1 : ℕ+) : ℕ) - 1) =
    L.addOp (Nat.rec (α 1) (fun n acc ↦ L.addOp acc (α (natEquivPNat (n + 1)))) ((k : ℕ) - 1))
      (α (k + 1))
  rw [h1, ← h2]

private lemma pnat_rec_aux {P : ℕ+ → Prop} (h1 : P 1) (hs : ∀ k : ℕ+, P k → P (k + 1)) (K : ℕ+) :
    P K := by
  have h : ∀ n : ℕ, P (natEquivPNat n) := fun n ↦ by
    induction n with
    | zero => rw [natEquivPNat_zero]; exact h1
    | succ n ih =>
      have hn : natEquivPNat (n + 1) = natEquivPNat n + 1 :=
        PNat.coe_inj.mp (by rw [pnat_coe_add_one, pnat_coe_natEquivPNat, pnat_coe_natEquivPNat])
      rw [hn]; exact hs (natEquivPNat n) ih
  have hKe : natEquivPNat ((K : ℕ) - 1) = K :=
    PNat.coe_inj.mp (by rw [pnat_coe_natEquivPNat]; exact Nat.sub_add_cancel K.pos)
  rw [← hKe]; exact h ((K : ℕ) - 1)

/-- The integral of `finSum L α K` equals the finite sum of the first `K` integrals. -/
lemma integral_finSum (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : ℕ+ → I) (K : ℕ+) :
    L.integral (finSum L α K) = ∑ j ∈ Finset.range (K : ℕ), L.integral (α (natEquivPNat j)) := by
  refine pnat_rec_aux (P := fun K ↦ L.integral (finSum L α K) =
      ∑ j ∈ Finset.range (K : ℕ), L.integral (α (natEquivPNat j))) ?_ ?_ K
  · rw [PNat.one_coe, Finset.sum_range_one, natEquivPNat_zero]; simp
  · intro k ih
    have hk : natEquivPNat (k : ℕ) = k + 1 :=
      PNat.coe_inj.mp (by rw [pnat_coe_natEquivPNat, pnat_coe_add_one])
    rw [finSum_add_one, L.pis2_int, ih, pnat_coe_add_one, Finset.sum_range_succ, hk]

/-- Forward domain/value witness for `finSum L α K` from an `interiorInter` point. -/
lemma finSum_exists_of_interiorInter (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (α : ℕ+ → I) (Φ : ((L.family.subseq α).domFamily.interiorInter 1).Carrier) (K : ℕ+) :
    ∃ u : (L.family.domFamily.subset (finSum L α K)).Carrier,
      (L.family.domFamily.subset (finSum L α K)).toFun u ≈
        ((L.family.subseq α).domFamily.interiorInter 1).toFun Φ ∧
      L.family.apply (finSum L α K) u =
        ∑ j ∈ Finset.range (K : ℕ),
          L.family.apply (α (natEquivPNat j)) (interElt L Φ (natEquivPNat j)) := by
  refine pnat_rec_aux (P := fun K ↦ ∃ u : (L.family.domFamily.subset (finSum L α K)).Carrier,
      (L.family.domFamily.subset (finSum L α K)).toFun u ≈
        ((L.family.subseq α).domFamily.interiorInter 1).toFun Φ ∧
      L.family.apply (finSum L α K) u =
        ∑ j ∈ Finset.range (K : ℕ),
          L.family.apply (α (natEquivPNat j)) (interElt L Φ (natEquivPNat j))) ?_ ?_ K
  · rw [PNat.one_coe, Finset.sum_range_one, natEquivPNat_zero]
    exact ⟨interElt L Φ 1, Setoid.refl _, rfl⟩
  · rintro k ⟨u, hu_dom, hu_val⟩
    have hk : natEquivPNat (k : ℕ) = k + 1 :=
      PNat.coe_inj.mp (by rw [pnat_coe_natEquivPNat, pnat_coe_add_one])
    obtain ⟨w, hw_dom, hw_val⟩ :=
      exists_addOp_pt L u (interElt L Φ (k + 1)) (Setoid.trans hu_dom (Φ.2 1 (k + 1)))
    refine ⟨domCast L (finSum_add_one L α k).symm w, ?_, ?_⟩
    · rw [domCast_toFun]; exact Setoid.trans hw_dom hu_dom
    · rw [domCast_apply, hw_val, hu_val, pnat_coe_add_one, Finset.sum_range_succ, hk]

private lemma finSum_extract (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : ℕ+ → I) (K : ℕ+)
    (u : (L.family.domFamily.subset (finSum L α K)).Carrier) :
    ∃ (v : ∀ m : ℕ+, (m : ℕ) ≤ (K : ℕ) → (L.family.domFamily.subset (α m)).Carrier)
      (val : ℕ+ → ℝ),
      (∀ (m : ℕ+) (hm : (m : ℕ) ≤ (K : ℕ)),
        (L.family.domFamily.subset (α m)).toFun (v m hm) ≈
          (L.family.domFamily.subset (finSum L α K)).toFun u ∧
        val m = L.family.apply (α m) (v m hm)) ∧
      L.family.apply (finSum L α K) u = ∑ j ∈ Finset.range (K : ℕ), val (natEquivPNat j) := by
  refine pnat_rec_aux (P := fun K ↦ ∀ (u : (L.family.domFamily.subset (finSum L α K)).Carrier),
      ∃ (v : ∀ m : ℕ+, (m : ℕ) ≤ (K : ℕ) → (L.family.domFamily.subset (α m)).Carrier)
        (val : ℕ+ → ℝ),
        (∀ (m : ℕ+) (hm : (m : ℕ) ≤ (K : ℕ)),
          (L.family.domFamily.subset (α m)).toFun (v m hm) ≈
            (L.family.domFamily.subset (finSum L α K)).toFun u ∧
          val m = L.family.apply (α m) (v m hm)) ∧
        L.family.apply (finSum L α K) u =
          ∑ j ∈ Finset.range (K : ℕ), val (natEquivPNat j)) ?_ ?_ K u
  · intro u
    let v : ∀ m : ℕ+, (m : ℕ) ≤ ((1 : ℕ+) : ℕ) → (L.family.domFamily.subset (α m)).Carrier :=
      fun m hm ↦ domCast L ((finSum_one L α).trans (congrArg α (PNat.coe_inj.mp
        (le_antisymm hm (PNat.one_coe ▸ Nat.succ_le_of_lt m.pos))).symm)) u
    refine ⟨v, fun _ ↦ L.family.apply (finSum L α 1) u, fun m hm ↦ ⟨?_, ?_⟩, ?_⟩
    · dsimp only [v]; rw [domCast_toFun]
    · dsimp only [v]; rw [domCast_apply]
    · rw [PNat.one_coe, Finset.sum_range_one]
  · intro k ih u
    let u' := domCast L (finSum_add_one L α k) u
    obtain ⟨u₁, u₂, hu₁, hu₂, hval⟩ := exists_of_addOp_pt L u'
    obtain ⟨v', val', hv', hsum'⟩ := ih u₁
    have hu' := domCast_toFun L (finSum_add_one L α k) u
    let v : ∀ m : ℕ+, (m : ℕ) ≤ ((k + 1 : ℕ+) : ℕ) →
        (L.family.domFamily.subset (α m)).Carrier := fun m hm ↦
      if h : (m : ℕ) ≤ (k : ℕ) then v' m h
      else domCast L (congrArg α (PNat.coe_inj.mp (by
        have hk1 := pnat_coe_add_one k; omega))) u₂
    let val : ℕ+ → ℝ := fun m ↦ if (m : ℕ) ≤ (k : ℕ) then val' m else L.family.apply (α (k + 1)) u₂
    refine ⟨v, val, fun m hm ↦ ?_, ?_⟩
    · dsimp only [v, val]; split_ifs with h
      · exact ⟨Setoid.trans (hv' m h).1 (hu' ▸ hu₁), (hv' m h).2⟩
      · refine ⟨by rw [domCast_toFun]; exact hu' ▸ hu₂, ?_⟩
        rw [domCast_apply]
    · rw [← domCast_apply L (finSum_add_one L α k) u]
      change L.family.apply (L.addOp (finSum L α k) (α (k + 1))) u' = _
      rw [hval, hsum', pnat_coe_add_one, Finset.sum_range_succ]; congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : (natEquivPNat j : ℕ) ≤ (k : ℕ) := by
          rw [pnat_coe_natEquivPNat]; exact Finset.mem_range.mp hj
        dsimp only [val]; split_ifs; rfl
      · have hn : ¬ (natEquivPNat (k : ℕ) : ℕ) ≤ (k : ℕ) := by rw [pnat_coe_natEquivPNat]; omega
        dsimp only [val]; split_ifs; rfl

/-- Patch a prefix element `u_sum` in `dom(finSum L α N)` with an aligned tail element `Φ` in
`interiorInter (α ∘ pnatShift N)` to obtain a full `interiorInter α` witness. -/
lemma patchTail_exists (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : ℕ+ → I)
    (N : ℕ+) (u_sum : (L.family.domFamily.subset (finSum L α N)).Carrier)
    (Φ : ((L.family.subseq (fun m ↦ α (pnatShift N m))).domFamily.interiorInter 1).Carrier)
    (halign : (L.family.domFamily.subset (finSum L α N)).toFun u_sum ≈
      ((L.family.subseq (fun m ↦ α (pnatShift N m))).domFamily.interiorInter 1).toFun Φ) :
    ∃ Ψ : ((L.family.subseq α).domFamily.interiorInter 1).Carrier,
      ((L.family.subseq α).domFamily.interiorInter 1).toFun Ψ ≈
        (L.family.domFamily.subset (finSum L α N)).toFun u_sum ∧
      (∑ k ∈ Finset.range (N : ℕ),
        L.family.apply (α (natEquivPNat k)) (interElt L Ψ (natEquivPNat k))) =
        L.family.apply (finSum L α N) u_sum ∧
      (∀ m : ℕ+, L.family.apply (α (pnatShift N m)) (interElt L Ψ (pnatShift N m)) =
        L.family.apply (α (pnatShift N m)) (interElt L Φ m)) := by
  obtain ⟨v, val, hv, hv_val⟩ := finSum_extract L α N u_sum
  let tail : ∀ m : ℕ+, (L.family.domFamily.subset (α m)).Carrier := fun m ↦
    if h : (m : ℕ) ≤ (N : ℕ) then v m h
    else domCast L (congrArg α (pnatShift_pnatDiff (by omega))) (interElt L Φ (pnatDiff m N))
  have htail_eq : ∀ m : ℕ+, (L.family.domFamily.subset (α m)).toFun (tail m) ≈
      (L.family.domFamily.subset (finSum L α N)).toFun u_sum := fun m ↦ by
    dsimp only [tail]; split_ifs with hm
    · exact (hv m hm).1
    · rw [domCast_toFun]; exact Setoid.trans (Φ.2 (pnatDiff m N) 1) (Setoid.symm halign)
  let Ψ : ((L.family.subseq α).domFamily.interiorInter 1).Carrier :=
    ⟨tail, fun m₁ m₂ ↦ Setoid.trans (htail_eq m₁) (Setoid.symm (htail_eq m₂))⟩
  refine ⟨Ψ, htail_eq 1, ?_, fun m ↦ ?_⟩
  · rw [hv_val]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hk : (natEquivPNat j : ℕ) ≤ (N : ℕ) := by
      rw [pnat_coe_natEquivPNat]; exact Finset.mem_range.mp hj
    change L.family.apply (α (natEquivPNat j)) (tail (natEquivPNat j)) = _
    dsimp only [tail]; simp only [hk, ↓reduceDIte]; exact (hv (natEquivPNat j) hk).2.symm
  · change L.family.apply (α (pnatShift N m)) (tail (pnatShift N m)) = _
    dsimp only [tail]; have hm := m.pos
    have hnot : ¬ (pnatShift N m : ℕ) ≤ (N : ℕ) := by rw [pnatShift_coe]; omega
    simp only [hnot, ↓reduceDIte]; rw [domCast_apply]
    exact L.family.apply_eq_of_equiv
      (congrArg (fun k ↦ α (pnatShift N k)) (pnatDiff_pnatShift N m) ▸ Setoid.refl _)
      (Φ.2 (pnatDiff (pnatShift N m) N) m)

/-- Non-negativity of the integral on non-negative partial functions in a pre-integration space. -/
theorem integral_nonneg_of_isNonneg (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i : I}
    (hi : (L.partialFun i).IsNonneg) : 0 ≤ L.integral i := by
  by_contra hlt; push Not at hlt
  let z : I := L.smulOp 0 i; let κ : ℕ+ → I := fun n ↦ if n = 1 then i else z
  have hz_nonneg : (L.partialFun z).IsNonneg := by
    have hpis := L.pis1_fun i 0
    rw [← PreIntegrationSpace.partialFun_def, ← PreIntegrationSpace.partialFun_def] at hpis
    exact (PartialFun.isNonneg_congr hpis).mp (pSmul_isNonneg le_rfl hi)
  have hκ_nonneg : ∀ n : ℕ+, (L.partialFun (κ n)).IsNonneg := fun n ↦ by
    by_cases hn : n = 1 <;> simp [κ, hn, hi, hz_nonneg]
  have hsum : HasSum (fun n : ℕ+ ↦ L.integral (κ n)) (L.integral i) := by
    have hfun : (fun n : ℕ+ ↦ L.integral (κ n)) = fun n ↦ if n = 1 then L.integral i else 0 := by
      funext n; by_cases hn : n = 1 <;> simp [κ, hn, z, L.pis1_int]
    rw [hfun]; exact hasSum_ite_eq 1 _
  obtain ⟨Φ, u, _, s, hs_sum, hs_lt⟩ := L.pis5 z κ hκ_nonneg (L.integral i) hsum
    (by simpa [z, L.pis1_int] using hlt)
  have hs_nonneg : 0 ≤ s := hs_sum.nonneg fun n ↦ hκ_nonneg n (interElt L Φ n)
  obtain ⟨a, _, ha_val⟩ := exists_of_smulOp_pt L 0 u
  linarith [show L.family.apply z u = 0 by rw [ha_val, zero_mul]]

/-- Monotonicity of the pre-integration space integral under pointwise comparison on the common
domain. -/
theorem integral_le_of_le (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i j : I}
    (h : ∀ p : ((L.partialFun i).dom.inter (L.partialFun j).dom).Carrier,
      L.family.apply i p.1.1 ≤ L.family.apply j p.1.2) : L.integral i ≤ L.integral j := by
  have hsub_nonneg : (pSub (L.partialFun j) (L.partialFun i)).IsNonneg := fun q ↦ by
    have hp := h ⟨(q.1.2, q.1.1), Setoid.symm q.2⟩; rw [pSub_toFun]
    have hq1 : (L.partialFun j).toFun q.1.1 = L.family.apply j q.1.1 := rfl
    have hq2 : (L.partialFun i).toFun q.1.2 = L.family.apply i q.1.2 := rfl
    rw [hq1, hq2]; linarith
  have hint := integral_nonneg_of_isNonneg L
    ((PartialFun.isNonneg_congr (L.pis_sub_fun j i)).mp hsub_nonneg)
  rw [L.pis_sub_int] at hint; linarith

/-- Triangle inequality for the pre-integration space integral: `|∫ i| ≤ ∫ |i|`. -/
theorem abs_integral_le_integral_abs (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) :
    |L.integral i| ≤ L.integral (L.absOp i) := by
  have hpos : L.integral i ≤ L.integral (L.absOp i) := integral_le_of_le L fun p ↦ by
    have hpis := L.pis3 i
    rw [← PreIntegrationSpace.partialFun_def, ← PreIntegrationSpace.partialFun_def] at hpis
    have hval := toFun_eq_of_equiv hpis p.2
    change |L.family.apply i p.1.1| = L.family.apply (L.absOp i) p.1.2 at hval
    rw [← hval]; exact le_abs_self _
  have hneg : -L.integral i ≤ L.integral (L.absOp i) := by
    have h := integral_le_of_le L (i := L.smulOp (-1) i) (j := L.absOp i) fun p ↦ by
      obtain ⟨u, hu, hval1⟩ := exists_of_smulOp_pt L (-1) p.1.1
      have hval2 := toFun_eq_of_equiv (L.pis3 i) (Setoid.trans hu p.2)
      change |L.family.apply i u| = L.family.apply (L.absOp i) p.1.2 at hval2
      rw [hval1, ← hval2, neg_one_mul]; exact neg_le_abs _
    simpa only [L.pis1_int, neg_one_mul] using h
  exact abs_le.mpr ⟨by linarith, hpos⟩

/-- Pointwise positivity extraction from a positive integral sum `0 < ∫ i + ∑_n ∫ α_n` of
non-negative functions `α_n`. -/
theorem exists_pos_hasSum_of_integral_add_pos (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (i : I) (α : ℕ+ → I) (hnonneg : ∀ n : ℕ+, (L.partialFun (α n)).IsNonneg)
    (s : ℝ) (hs : HasSum (fun n : ℕ+ ↦ L.integral (α n)) s) (hpos : 0 < L.integral i + s) :
    ∃ (p : ((L.partialFun i).dom.inter ((L.family.subseq α).domFamily.interiorInter 1)).Carrier)
      (t : ℝ),
      HasSum (fun n : ℕ+ ↦ L.family.apply (α n) (p.1.2.1 n)) t ∧
        0 < L.family.apply i p.1.1 + t := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((pnat_tendsto_shift (fun n : ℕ+ ↦ L.integral (α n)))
      (Iio_mem_nhds (by positivity : (0 : ℝ) < (L.integral i + s) / 2)))
  let N : ℕ+ := Nat.succPNat N₀
  have hRN_lt : ∑' m : ℕ+, L.integral (α (pnatShift N m)) < (L.integral i + s) / 2 :=
    hN₀ N (by dsimp only [N]; rw [Nat.succPNat_coe]; omega)
  let κ : ℕ+ → I := fun m ↦ α (pnatShift N m)
  let j : I := L.addOp i (finSum L α N)
  have hκ_has : HasSum (fun m : ℕ+ ↦ L.integral (κ m))
      (s - ∑ k ∈ Finset.range (N : ℕ), L.integral (α (natEquivPNat k))) :=
    (pnat_hasSum_shift_iff N).mpr hs
  have hlt_pis5 :
      s - ∑ k ∈ Finset.range (N : ℕ), L.integral (α (natEquivPNat k)) < L.integral j := by
    rw [hκ_has.tsum_eq] at hRN_lt; rw [L.pis2_int, integral_finSum]; linarith
  obtain ⟨Φ, u, hΦu, s', hs'_sum, hs'_lt⟩ := L.pis5 j κ (fun m ↦ hnonneg _) _ hκ_has hlt_pis5
  obtain ⟨u₀, u_sum, hu₀, hu_sum, hj_val⟩ := exists_of_addOp_pt L u
  obtain ⟨Ψ, hΨ_eq, hΨ_pre, hΨ_shift⟩ :=
    patchTail_exists L α N u_sum Φ (Setoid.trans hu_sum (Setoid.symm hΦu))
  let p : ((L.partialFun i).dom.inter ((L.family.subseq α).domFamily.interiorInter 1)).Carrier :=
    ⟨(u₀, Ψ), Setoid.trans hu₀ (Setoid.trans (Setoid.symm hu_sum) (Setoid.symm hΨ_eq))⟩
  let t : ℝ := s' + ∑ k ∈ Finset.range (N : ℕ), L.family.apply (α (natEquivPNat k))
    (interElt L Ψ (natEquivPNat k))
  have ht_sum : HasSum (fun n : ℕ+ ↦ L.family.apply (α n) (p.1.2.1 n)) t := by
    change HasSum (fun n : ℕ+ ↦ L.family.apply (α n) (interElt L Ψ n)) t
    refine (pnat_hasSum_shift_iff N).mp ?_
    have hsub : t - ∑ k ∈ Finset.range (N : ℕ), L.family.apply (α (natEquivPNat k))
        (interElt L Ψ (natEquivPNat k)) = s' := by ring
    rw [hsub]
    change HasSum (fun m : ℕ+ ↦ L.family.apply (κ m) (interElt L Φ m)) s' at hs'_sum
    exact hs'_sum.congr_fun fun m ↦ (hΨ_shift m).symm ▸ rfl
  have hs'_nonneg : 0 ≤ s' := hs'_sum.nonneg fun m ↦ hnonneg _ (interElt L Φ m)
  refine ⟨p, t, ht_sum, ?_⟩
  change 0 < L.family.apply i u₀ + t
  dsimp only [t]; rw [hΨ_pre]; linarith [hj_val]

end PreIntegrationLemmas

/-! ### 3. Canonical Representations and Partial Functions (Definition 10.2) -/

section CanonicalDefs
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

/-- A canonical representation in `I₁`: a sequence `α : ℕ+ → I` whose integrals of absolute
values `∑_{n ∈ ℕ+} ∫ |α_n|` converge. -/
@[ext]
structure CanonRep (L : PreIntegrationSpace.{uᵢ, u, v} X I) where
  /-- The underlying `ℕ+`-indexed sequence in `I`. -/
  seq : ℕ+ → I
  /-- Summability of `n ↦ L.integral (L.absOp (seq n))`. -/
  summable_abs : Summable fun n : ℕ+ ↦ L.integral (L.absOp (seq n))

namespace CanonRep

/-- Coercion of a `CanonRep` to its underlying `ℕ+`-indexed sequence in `I`. -/
instance instFunLike {L : PreIntegrationSpace.{uᵢ, u, v} X I} : FunLike (CanonRep L) ℕ+ I where
  coe α := α.seq
  coe_injective α β h := by cases α; cases β; congr

/-- Simplification of a coerced `CanonRep.mk`. -/
@[simp] lemma coe_mk {L : PreIntegrationSpace.{uᵢ, u, v} X I} (seq : ℕ+ → I)
    (h : Summable fun n : ℕ+ ↦ L.integral (L.absOp (seq n))) :
    ((CanonRep.mk seq h : CanonRep L) : ℕ+ → I) = seq := rfl

/-- `α.seq` simplifies to the function coercion `⇑α`. -/
@[simp] lemma seq_eq_coe {L : PreIntegrationSpace.{uᵢ, u, v} X I} (α : CanonRep L) :
    α.seq = α := rfl

/-- Pointwise extensionality characterization for `CanonRep`. -/
lemma ext_apply {L : PreIntegrationSpace.{uᵢ, u, v} X I} {α β : CanonRep L} :
    α = β ↔ ∀ n : ℕ+, α n = β n :=
  DFunLike.ext_iff

end CanonRep

/-- The canonical domain `ν₀(α)` of `α : CanonRep L`: points in `⋂_{n ∈ ℕ+} dom(α_n)` where
`∑_{n ∈ ℕ+} |f_{α_n}(x)|` is summable. -/
@[expose] def canonDom (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L) :
    BishopSubset.{u, v} X where
  Carrier := { Φ : ((L.family.subseq α).domFamily.interiorInter 1).Carrier //
    Summable fun n : ℕ+ ↦ |L.family.apply (α n) (Φ.1 n)| }
  setoid := Setoid.comap
    (fun Φ : { Φ : ((L.family.subseq α).domFamily.interiorInter 1).Carrier //
      Summable fun n : ℕ+ ↦ |L.family.apply (α n) (Φ.1 n)| } ↦
      ((L.family.subseq α).domFamily.interiorInter 1).toFun Φ.1)
    inferInstance
  toFun Φ := ((L.family.subseq α).domFamily.interiorInter 1).toFun Φ.1
  map_equiv h := h
  inj_of_equiv h := h

/-- Domain element extraction for `(canonDom L α).Carrier`. -/
@[expose] def canonDomElt (L : PreIntegrationSpace.{uᵢ, u, v} X I) {α : CanonRep L}
    (Φ : (canonDom L α).Carrier) (n : ℕ+) : (L.family.domFamily.subset (α n)).Carrier :=
  Φ.1.1 n

lemma canonDomElt_def (L : PreIntegrationSpace.{uᵢ, u, v} X I) {α : CanonRep L}
    (Φ : (canonDom L α).Carrier) (n : ℕ+) : canonDomElt L Φ n = Φ.1.1 n := rfl

/-- Evaluation of `(canonDom L α).toFun` at index `1`. -/
@[simp, grind =] lemma canonDom_toFun (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L)
    (Φ : (canonDom L α).Carrier) :
    (canonDom L α).toFun Φ = (L.family.domFamily.subset (α 1)).toFun (canonDomElt L Φ 1) := rfl

/-- Definitional characterization of `(canonDom L α).toFun` via `interiorInter`. -/
lemma canonDom_toFun_interiorInter (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L)
    (Φ : (canonDom L α).Carrier) :
    (canonDom L α).toFun Φ = ((L.family.subseq α).domFamily.interiorInter 1).toFun Φ.1 := rfl

/-- Image equivalence between `(canonDom L α).toFun Φ` and the `n`-th component of `Φ`. -/
lemma canonDom_toFun_eq (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L)
    (Φ : (canonDom L α).Carrier) (n : ℕ+) :
    (canonDom L α).toFun Φ ≈ (L.family.domFamily.subset (α n)).toFun (canonDomElt L Φ n) :=
  Φ.1.2 1 n

/-- Absolute pointwise summability for every element of `(canonDom L α).Carrier`. -/
lemma canonDom_summable_abs (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L)
    (Φ : (canonDom L α).Carrier) :
    Summable fun n : ℕ+ ↦ |L.family.apply (α n) (canonDomElt L Φ n)| :=
  Φ.2

/-- Pointwise summability for every element of `(canonDom L α).Carrier`. -/
lemma canonDom_summable (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L)
    (Φ : (canonDom L α).Carrier) :
    Summable fun n : ℕ+ ↦ L.family.apply (α n) (canonDomElt L Φ n) :=
  Φ.2.of_abs

/-- Equivalence in `(canonDom L α).Carrier` coincides with pointwise equivalence of components. -/
lemma canonDom_equiv_iff (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L)
    (Φ Ψ : (canonDom L α).Carrier) : (Φ ≈ Ψ) ↔ DepOpEquiv Φ.1.1 Ψ.1.1 := by
  rw [BishopSubset.equiv_iff, canonDom_toFun_interiorInter, canonDom_toFun_interiorInter,
    ← BishopSubset.equiv_iff, SubsetFamily.interiorInter_equiv_iff_depOpEquiv]

/-- Constructor for elements of `(canonDom L α).Carrier` without unfolding `canonDom`. -/
@[expose] def canonDomMk (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L)
    (Φ : ∀ n : ℕ+, (L.family.domFamily.subset (α n)).Carrier)
    (hcompat : ∀ m n : ℕ+,
      (L.family.domFamily.subset (α m)).toFun (Φ m) ≈
        (L.family.domFamily.subset (α n)).toFun (Φ n))
    (hsum : Summable fun n : ℕ+ ↦ |L.family.apply (α n) (Φ n)|) :
    (canonDom L α).Carrier :=
  ⟨⟨Φ, hcompat⟩, hsum⟩

@[simp] lemma canonDomMk_elt (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L)
    (Φ : ∀ n : ℕ+, (L.family.domFamily.subset (α n)).Carrier)
    (hcompat : ∀ m n : ℕ+,
      (L.family.domFamily.subset (α m)).toFun (Φ m) ≈
        (L.family.domFamily.subset (α n)).toFun (Φ n))
    (hsum : Summable fun n : ℕ+ ↦ |L.family.apply (α n) (Φ n)|) (n : ℕ+) :
    canonDomElt L (canonDomMk L α Φ hcompat hsum) n = Φ n := rfl

lemma canonDomMk_toFun (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L)
    (Φ : ∀ n : ℕ+, (L.family.domFamily.subset (α n)).Carrier)
    (hcompat : ∀ m n : ℕ+,
      (L.family.domFamily.subset (α m)).toFun (Φ m) ≈
        (L.family.domFamily.subset (α n)).toFun (Φ n))
    (hsum : Summable fun n : ℕ+ ↦ |L.family.apply (α n) (Φ n)|) :
    (canonDom L α).toFun (canonDomMk L α Φ hcompat hsum) =
      (L.family.domFamily.subset (α 1)).toFun (Φ 1) := rfl

/-- Existential witness specification for `canonDomMk`, hiding the internal summability proof. -/
lemma canonDomMk_spec (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L)
    (seq : ∀ n : ℕ+, (L.family.domFamily.subset (α n)).Carrier) {x₀ : X}
    (hx : ∀ n : ℕ+, (L.family.domFamily.subset (α n)).toFun (seq n) ≈ x₀)
    (hsum : Summable fun n : ℕ+ ↦ |L.family.apply (α n) (seq n)|) :
    ∃ Φ : (canonDom L α).Carrier,
      (canonDom L α).toFun Φ ≈ x₀ ∧ ∀ n : ℕ+, canonDomElt L Φ n = seq n :=
  ⟨canonDomMk L α seq (fun m n ↦ Setoid.trans (hx m) (Setoid.symm (hx n))) hsum,
    by rw [canonDomMk_toFun]; exact hx 1, fun _ ↦ rfl⟩

/-- The canonically integrable partial function `g_α(x) = ∑_{n ∈ ℕ+} f_{α_n}(x)` on
`canonDom L α`. -/
@[expose]
noncomputable def canonPartialFun (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L) :
    PartialFun.{u, v, 0} X ℝ where
  dom := canonDom L α
  toFun Φ := ∑' n : ℕ+, L.family.apply (α n) (canonDomElt L Φ n)
  map_equiv {Φ Ψ} h := by
    have hdep : DepOpEquiv Φ.1.1 Ψ.1.1 := (canonDom_equiv_iff L α Φ Ψ).mp h
    rw [real_equiv_iff]
    exact tsum_congr fun n ↦ (real_equiv_iff _ _).mp
      (L.family.apply_map_equiv (α n) ((depOpEquiv_def _ _).mp hdep n))

@[simp] lemma canonPartialFun_dom (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L) :
    (canonPartialFun L α).dom = canonDom L α := rfl

@[simp, grind =] lemma canonPartialFun_toFun (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (α : CanonRep L) (Φ : (canonDom L α).Carrier) :
    (canonPartialFun L α).toFun Φ = ∑' n : ℕ+, L.family.apply (α n) (canonDomElt L Φ n) := rfl

/-- Every canonically integrable partial function `canonPartialFun L α` is strongly extensional. -/
theorem canonPartialFun_isSE (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L) :
    (canonPartialFun L α).IsStronglyExtensional := by
  have hse_fam : L.family.IsStronglyExtensional := L.isSE
  let iA : SubsetEmbedding (canonDom L α) ((L.family.subseq α).domFamily.interiorInter 1) :=
    ⟨fun Φ ↦ Φ.1, fun _ ↦ Setoid.refl _⟩
  let hsum : ∀ Φ : (canonDom L α).Carrier,
      ∃ l : ℝ, HasSeriesSum (fun n : ℕ+ ↦ L.family.apply (α n) ((iA Φ).1 n)) l :=
    fun Φ ↦ ⟨_, HasSum.hasSeriesSum (canonDom_summable L α Φ).hasSum⟩
  have hse_sig : (sigmaPartialFun L.family α (canonDom L α) iA hsum).IsStronglyExtensional :=
    sigmaPartialFun_isStronglyExtensional L.family α (canonDom L α) iA hsum
  intro (Φ : (canonDom L α).Carrier) (Ψ : (canonDom L α).Carrier) hne
  have hΦ := sigmaPartialFun_toFun_of_summable L.family α (canonDom L α) iA hsum Φ
    (canonDom_summable L α Φ)
  have hΨ := sigmaPartialFun_toFun_of_summable L.family α (canonDom L α) iA hsum Ψ
    (canonDom_summable L α Ψ)
  rw [canonPartialFun_toFun, canonPartialFun_toFun] at hne
  change ∑' n : ℕ+, L.family.apply (α n) ((iA Φ).1 n) ≢
    ∑' n : ℕ+, L.family.apply (α n) ((iA Ψ).1 n) at hne
  rw [← hΦ, ← hΨ] at hne
  exact hse_sig hne

/-- The raw `CanonRep L`-indexed family of canonically integrable partial functions over
`eqSetoid (CanonRep L)`. -/
@[expose] noncomputable def canonRawFamily (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    @PartialFunFamily (CanonRep L) X ℝ (eqSetoid (CanonRep L)) _ _ :=
  @PartialFunFamily.mk (CanonRep L) X ℝ (eqSetoid (CanonRep L)) _ _
    (@SubsetFamily.mk (CanonRep L) X (eqSetoid (CanonRep L)) _ (canonDom L)
      (fun h ↦ (eqSetoid_r _ _).mp h ▸ SubsetEmbedding.id _) (fun _ Φ ↦ Setoid.refl Φ))
    (fun α Φ ↦ (canonPartialFun L α).toFun Φ) (fun α {_ _} h ↦ (canonPartialFun L α).map_equiv h)
    (fun {α β} h Φ ↦ by
      have heq : α = β := (eqSetoid_r α β).mp h; subst heq
      exact (canonPartialFun L α).map_equiv (Setoid.refl Φ))

@[simp] lemma canonRawFamily_partialFun (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (α : CanonRep L) :
    (@PartialFunFamily.partialFun (CanonRep L) X ℝ (eqSetoid (CanonRep L)) _ _
      (canonRawFamily L) α) = canonPartialFun L α := rfl

/-- The canonical setoid on `CanonRep L`, identifying sequences whose canonically integrable
partial functions are equivalent. -/
@[expose, instance_reducible]
noncomputable def canonSetoid (L : PreIntegrationSpace.{uᵢ, u, v} X I) : Setoid (CanonRep L) :=
  @partialFunIndexSetoid (CanonRep L) X ℝ (eqSetoid (CanonRep L)) _ _ (canonRawFamily L)

/-- Scoped setoid instance on `CanonRep L` given by `canonSetoid L`. -/
@[instance_reducible]
noncomputable scoped instance instSetoidCanonRep (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    Setoid (CanonRep L) := canonSetoid L

/-- Definitional unfolding of `canonSetoid L`. -/
lemma canonSetoid_def (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    canonSetoid L =
      @partialFunIndexSetoid (CanonRep L) X ℝ (eqSetoid (CanonRep L)) _ _ (canonRawFamily L) := rfl

/-- Equivalence on `CanonRep L` coincides with `PartialFun.Equiv` of canonical partial
functions. -/
@[grind =] lemma canonRep_equiv_iff (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (α β : CanonRep L) :
    (α ≈ β) ↔ PartialFun.Equiv (canonPartialFun L α) (canonPartialFun L β) := by
  simpa only [canonRawFamily_partialFun] using
    @partialFunIndexSetoid_r (CanonRep L) X ℝ (eqSetoid (CanonRep L)) _ _ (canonRawFamily L) α β

/-- The `CanonRep L`-indexed set of canonically integrable partial functions. -/
@[expose] noncomputable def canonPartialFunFamily (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    PartialFunFamily.{uᵢ, u, v, 0} (CanonRep L) X ℝ :=
  @PartialFunFamily.reindexedSet (CanonRep L) X ℝ (eqSetoid (CanonRep L)) _ _ (canonRawFamily L)

@[simp] lemma canonPartialFunFamily_partialFun (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (α : CanonRep L) :
    (canonPartialFunFamily L).partialFun α = canonPartialFun L α :=
  @PartialFunFamily.reindexedSet_partialFun (CanonRep L) X ℝ
    (eqSetoid (CanonRep L)) _ _ (canonRawFamily L) α

/-- `canonPartialFunFamily L` is strongly extensional. -/
theorem canonPartialFunFamily_isStronglyExtensional (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    (canonPartialFunFamily L).IsStronglyExtensional :=
  @PartialFunFamily.reindexedSet_isStronglyExtensional (CanonRep L) X ℝ
    (eqSetoid (CanonRep L)) _ _ _ _ (canonRawFamily L)
    (@PartialFunFamily.IsStronglyExtensional.mk (CanonRep L) X ℝ
      (eqSetoid (CanonRep L)) _ _ _ _ _ fun α ↦ by
        rw [canonRawFamily_partialFun]; exact canonPartialFun_isSE L α)

/-- `canonPartialFunFamily L` is a set of partial functions. -/
theorem canonPartialFunFamily_isPartialFunSet (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    (canonPartialFunFamily L).IsPartialFunSet :=
  @PartialFunFamily.reindexedSet_isPartialFunSet (CanonRep L) X ℝ
    (eqSetoid (CanonRep L)) _ _ (canonRawFamily L)

/-- The canonical embedding `h : I → CanonRep L` sending `i` to `(i, 0 • i, 0 • i, ...)`. -/
@[expose]
noncomputable def canonEmbed (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) : CanonRep L where
  seq n := if n = 1 then i else L.smulOp 0 i
  summable_abs := by
    have hfun : (fun n : ℕ+ ↦ L.integral (L.absOp (if n = 1 then i else L.smulOp 0 i))) =
        fun n ↦ if n = 1 then L.integral (L.absOp i) else 0 := by
      funext n; by_cases hn : n = 1 <;> simp [hn, integral_absOp_smulOp]
    rw [hfun]; exact ⟨L.integral (L.absOp i), hasSum_ite_eq 1 _⟩

@[simp] lemma canonEmbed_apply_one (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) :
    canonEmbed L i 1 = i := rfl

@[simp] lemma canonEmbed_apply_of_ne_one (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I)
    {n : ℕ+} (hn : n ≠ 1) : canonEmbed L i n = L.smulOp 0 i := by
  change (if n = 1 then i else L.smulOp 0 i) = L.smulOp 0 i; simp [hn]

/-- The partial function of `canonEmbed L i` is equivalent to `L.partialFun i`. -/
theorem canonPartialFun_canonEmbed_equiv (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) :
    PartialFun.Equiv (canonPartialFun L (canonEmbed L i)) (L.partialFun i) := by
  refine partialFun_real_equiv_iff_forall_exists.mpr
    ⟨fun (Φ : (canonDom L (canonEmbed L i)).Carrier) ↦ ?_,
     fun (a : (L.family.domFamily.subset i).Carrier) ↦ ?_⟩
  · refine ⟨domCast L (canonEmbed_apply_one L i) (canonDomElt L Φ 1), ?_, ?_⟩
    · change (L.family.domFamily.subset i).toFun _ ≈ _; rw [domCast_toFun]
      exact Setoid.symm (canonDom_toFun_eq L (canonEmbed L i) Φ 1)
    · change L.family.apply i _ = (canonPartialFun L (canonEmbed L i)).toFun Φ
      rw [domCast_apply, canonPartialFun_toFun]
      have hterm : (fun n : ℕ+ ↦ L.family.apply (canonEmbed L i n) (canonDomElt L Φ n)) =
          fun n ↦ if n = 1 then L.family.apply (canonEmbed L i 1) (canonDomElt L Φ 1) else 0 := by
        funext n; by_cases hn : n = 1
        · subst hn; rfl
        · simp only [hn, ↓reduceIte]
          have h := canonEmbed_apply_of_ne_one L i hn
          obtain ⟨u, _, hval⟩ := exists_of_smulOp_pt L 0 (domCast L h (canonDomElt L Φ n))
          rw [← domCast_apply L h (canonDomElt L Φ n), hval, zero_mul]
      rw [hterm, tsum_ite_eq]
  · obtain ⟨b, hb_dom, hb_val⟩ := exists_smulOp_pt L 0 a
    let seq : ∀ n : ℕ+, (L.family.domFamily.subset (canonEmbed L i n)).Carrier := fun n ↦
      if h : n = 1 then domCast L (by rw [h, canonEmbed_apply_one]) a
      else domCast L (canonEmbed_apply_of_ne_one L i h).symm b
    have hseq_eq : ∀ n, (L.family.domFamily.subset (canonEmbed L i n)).toFun (seq n) ≈
        (L.family.domFamily.subset i).toFun a := fun n ↦ by
      dsimp only [seq]; split_ifs <;> rw [domCast_toFun]; exact hb_dom
    have hsum_abs : Summable fun n ↦ |L.family.apply (canonEmbed L i n) (seq n)| := by
      have hfun : (fun n : ℕ+ ↦ |L.family.apply (canonEmbed L i n) (seq n)|) =
          fun n ↦ if n = 1 then |L.family.apply i a| else 0 := by
        funext n; dsimp only [seq]; split_ifs
        · rw [domCast_apply]
        · rw [domCast_apply, hb_val, zero_mul, abs_zero]
      rw [hfun]; exact ⟨|L.family.apply i a|, hasSum_ite_eq 1 _⟩
    obtain ⟨Φ, hΦ_dom, hΦ_elt⟩ := canonDomMk_spec L (canonEmbed L i) seq hseq_eq hsum_abs
    refine ⟨Φ, hΦ_dom, ?_⟩
    change (canonPartialFun L (canonEmbed L i)).toFun Φ = L.family.apply i a
    rw [canonPartialFun_toFun]
    have hfun : (fun n : ℕ+ ↦ L.family.apply (canonEmbed L i n) (canonDomElt L Φ n)) =
        fun n ↦ if n = 1 then L.family.apply i a else 0 := by
      funext n; rw [hΦ_elt]; dsimp only [seq]; split_ifs
      · rw [domCast_apply]
      · rw [domCast_apply, hb_val, zero_mul]
    rw [hfun, tsum_ite_eq]

/-- The canonical embedding `canonEmbed L : I → CanonRep L` preserves and reflects equivalence. -/
theorem canonEmbed_equiv_iff (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i j : I) :
    canonEmbed L i ≈ canonEmbed L j ↔ i ≈ j := by
  rw [canonRep_equiv_iff]
  refine ⟨fun h ↦ L.isSet_inj_equiv ?_, fun h ↦ ?_⟩
  · exact PartialFun.equiv_trans (PartialFun.equiv_symm (canonPartialFun_canonEmbed_equiv L i))
      (PartialFun.equiv_trans h (canonPartialFun_canonEmbed_equiv L j))
  · exact PartialFun.equiv_trans (canonPartialFun_canonEmbed_equiv L i)
      (PartialFun.equiv_trans (L.partialFun_equiv_of_equiv h)
        (PartialFun.equiv_symm (canonPartialFun_canonEmbed_equiv L j)))

/-- `canonEmbed L` preserves equivalence `i ≈ j`. -/
lemma canonEmbed_congr (L : PreIntegrationSpace.{uᵢ, u, v} X I) {i j : I} (h : i ≈ j) :
    canonEmbed L i ≈ canonEmbed L j := (canonEmbed_equiv_iff L i j).mpr h

end CanonicalDefs

end Papers.arxiv_2207_08684.BishopMeasure
