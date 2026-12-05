module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "A note on reduction of tiling problems", arXiv:2211.07140,
   https://arxiv.org/abs/2211.07140. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07140.TilingLogicSentences

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Internal Lattice Rigidity and Kernel Lifting inside Models of `tilingBaseTheory`

Lifts discrete integer divisibility, kernel projection injectivity on standard vectors, first-order
induction propagation, fundamental-domain properties, and Lemma 2.1(a)/(c) rigid-tile
characterizations into `ZVec d M'` and `Grp d M'` for arbitrary models
$M' \models \mathrm{tilingBaseTheory}\,d\,\pi\,hD$.

## Main declarations

- `Papers.arxiv_2211_07140.zring_dvd_of_int_mul`,
  `Papers.arxiv_2211_07140.zring_exists_nat_lt`: discrete ordered ring divisibility and
  bounded standard-integer extraction in `ZRing d M'`.
- `Papers.arxiv_2211_07140.piM_castVec_eq_iff`: standard kernel faithfulness
  $\pi^{M'}(\iota(u)) = \pi^{M'}(\iota(v)) \iff \pi(u) = \pi(v)$ via rational left-inverse
  lifting.
- `Papers.arxiv_2211_07140.InternalZSet.add_zvecSmul_mem_of_step`,
  `Papers.arxiv_2211_07140.nsmul_zvec_injective`: internal induction closure and
  $N$-scaling injectivity on `ZVec d M'`.
- `Papers.arxiv_2211_07140.castVec_T_fundamentalDomain`,
  `Papers.arxiv_2211_07140.castVec_T_isDirectSum`,
  `Papers.arxiv_2211_07140.castVec_directSum_T_tuple_eq`,
  `Papers.arxiv_2211_07140.castVec_T_tuple_directSum`: internal versions of Lemma 2.1(a), (b),
  and (c) inside `ZVec d M'`.

## Source correspondence

- `reduction_paper.tex` (`arXiv:2211.07140`):
  -  (lines 196–201, proof lines 444–446) and
     (lines 208–220): internalizing Lemma 2.1 and divisibility/induction
    arguments inside models of `tilingBaseTheory`.

## Formalization Notes

None.
-/

public section

open Function Set FirstOrder FirstOrder.Language
open scoped Pointwise

namespace Papers.arxiv_2211_07140

/-! ### Divisibility, Standard-Integer Bounds, and Standard Kernel Faithfulness -/

section IntegerArithmeticAndKernel

theorem zring_dvd_of_int_mul {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {Δ : ℕ} (hΔ : 0 < Δ) {a : ℤ} {c : ZRing d M'}
    (h : let _ : CommRing (ZRing d M') := zringCommRing hM
         (a : ZRing d M') = (Δ : ZRing d M') * c) :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    c = ((a / (Δ : ℤ) : ℤ) : ZRing d M') ∧ (Δ : ℤ) ∣ a := by
  intro _
  let _ : LinearOrder (ZRing d M') := zringLinearOrder hM
  let _ : IsStrictOrderedRing (ZRing d M') := zringIsStrictOrderedRing hM
  let q : ℤ := a / (Δ : ℤ)
  let r : ℤ := a % (Δ : ℤ)
  have hΔposZ : (0 : ℤ) < (Δ : ℤ) := Int.natCast_pos.mpr hΔ
  have hdiv : (Δ : ℤ) * q + r = a := Int.mul_ediv_add_emod a (Δ : ℤ)
  have hr0 : (0 : ℤ) ≤ r := Int.emod_nonneg a hΔposZ.ne'
  have hrΔ : r < (Δ : ℤ) := Int.emod_lt_of_pos a hΔposZ
  have hΔposM : (0 : ZRing d M') < (Δ : ZRing d M') := by exact_mod_cast hΔ
  have hrM0 : (0 : ZRing d M') ≤ (r : ZRing d M') := by exact_mod_cast hr0
  have hrMΔ : (r : ZRing d M') < (Δ : ZRing d M') := by exact_mod_cast hrΔ
  have hreq : (r : ZRing d M') = (Δ : ZRing d M') * (c - (q : ZRing d M')) := by
    have ha : ((Δ : ℤ) * q + r : ℤ) = a := hdiv
    have hcast : (Δ : ZRing d M') * (q : ZRing d M') + (r : ZRing d M') = (a : ZRing d M') := by
      exact_mod_cast ha
    calc (r : ZRing d M') = (a : ZRing d M') - (Δ : ZRing d M') * (q : ZRing d M') := by
          rw [← hcast]; ring
      _ = (Δ : ZRing d M') * c - (Δ : ZRing d M') * (q : ZRing d M') := by rw [h]
      _ = (Δ : ZRing d M') * (c - (q : ZRing d M')) := by ring
  rcases lt_trichotomy (c - (q : ZRing d M')) 0 with hneg | hzero | hpos
  · have hpos' : (0 : ZRing d M') < (q : ZRing d M') - c := sub_pos.mpr (sub_lt_zero.mp hneg)
    have h1 : (1 : ZRing d M') ≤ (q : ZRing d M') - c := zring_discrete hM _ hpos'
    have hmul : (Δ : ZRing d M') ≤ (Δ : ZRing d M') * ((q : ZRing d M') - c) := by
      simpa using mul_le_mul_of_nonneg_left h1 hΔposM.le
    have hneg_r : (Δ : ZRing d M') * ((q : ZRing d M') - c) = -(r : ZRing d M') := by
      rw [hreq]; ring
    rw [hneg_r] at hmul
    exact absurd (lt_of_lt_of_le hΔposM (hmul.trans (neg_nonpos.mpr hrM0))) (lt_irrefl _)
  · have hc : c = (q : ZRing d M') := sub_eq_zero.mp hzero
    have hr_zero : (r : ZRing d M') = 0 := by rw [hreq, hzero, mul_zero]
    have hrZ : r = 0 := Int.cast_injective (hr_zero.trans Int.cast_zero.symm)
    refine ⟨hc, ?_⟩
    rw [← hdiv, hrZ, add_zero]
    exact dvd_mul_right (Δ : ℤ) q
  · have h1 : (1 : ZRing d M') ≤ c - (q : ZRing d M') := zring_discrete hM _ hpos
    have hmul : (Δ : ZRing d M') ≤ (Δ : ZRing d M') * (c - (q : ZRing d M')) := by
      simpa using mul_le_mul_of_nonneg_left h1 hΔposM.le
    rw [← hreq] at hmul
    exact absurd (lt_of_le_of_lt hmul hrMΔ) (lt_irrefl _)

theorem zring_exists_nat_lt {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (N : ℕ) :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    let _ : LinearOrder (ZRing d M') := zringLinearOrder hM
    ∀ r : ZRing d M', (0 : ZRing d M') ≤ r → r < (N : ZRing d M') →
      ∃ n : ℕ, n < N ∧ r = (n : ZRing d M') := by
  intro _ _
  let _ : IsStrictOrderedRing (ZRing d M') := zringIsStrictOrderedRing hM
  induction N with
  | zero =>
    intro r hr0 hrlt
    rw [Nat.cast_zero] at hrlt
    exact absurd (lt_of_le_of_lt hr0 hrlt) (lt_irrefl _)
  | succ N ih =>
    intro r hr0 hrlt
    rw [Nat.cast_succ] at hrlt
    rcases lt_or_ge r (N : ZRing d M') with hlt | hge
    · obtain ⟨n, hn, rfl⟩ := ih r hr0 hlt
      exact ⟨n, Nat.lt_succ_of_lt hn, rfl⟩
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · exact ⟨N, Nat.lt_succ_self N, rfl⟩
      · have h1 : (1 : ZRing d M') ≤ r - (N : ZRing d M') :=
          zring_discrete hM _ (sub_pos.mpr hgt)
        have hle : (N : ZRing d M') + 1 ≤ r := le_sub_iff_add_le'.mp h1
        exact absurd (lt_of_le_of_lt hle hrlt) (lt_irrefl _)

private lemma zvecEquiv_finset_sum {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {ι : Type*} (s : Finset ι) (f : ι → ZVec d M') (i : Fin d) :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    zvecEquiv hM (∑ l ∈ s, f l) i = ∑ l ∈ s, zvecEquiv hM (f l) i := by
  intro _ _
  classical
  induction s using Finset.induction_on with
  | empty => simp [zvecEquiv_zero hM]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, zvecEquiv_add hM, ih]

theorem piM_castVec_eq_iff {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {u v : Fin d → ℤ} :
    piM hM (castVec hM u) = piM hM (castVec hM v) ↔ π u = π v := by
  let _ : CommRing (ZRing d M') := zringCommRing hM
  let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
  let _ : AddCommGroup (Grp d M') := grpAddCommGroup hM
  suffices h0 : ∀ w : Fin d → ℤ, piM hM (castVec hM w) = 0 ↔ π w = 0 by
    have hsub := h0 (u - v)
    rw [map_sub (castVec hM), map_sub (piM hM), sub_eq_zero, map_sub π, sub_eq_zero] at hsub
    exact hsub
  intro w
  constructor
  · intro hpi
    obtain ⟨c, hc⟩ := piM_ker_span hM hpi
    let r : ℕ := kerRank π
    let T : (Fin r → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
      { toFun := fun y i ↦ ∑ l : Fin r, y l * (kerBasis π l i : ℚ)
        map_add' := fun x y ↦ funext fun i ↦ by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun a x ↦ funext fun i ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
    have hT_ker : LinearMap.ker T = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro y hy
      let K : ℕ := ∏ l : Fin r, (y l).den
      have hK_pos : 0 < K := Finset.prod_pos fun l _ ↦ (y l).pos
      let z : Fin r → ℤ := fun l ↦ (y l).num * ((K / (y l).den : ℕ) : ℤ)
      have hz_eq : ∀ l : Fin r, (z l : ℚ) = (K : ℚ) * y l := by
        intro l
        have hdvd : (y l).den ∣ K := Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
        have hden_ne : ((y l).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (y l).den_nz
        calc (z l : ℚ) = ((y l).num : ℚ) * ((K / (y l).den : ℕ) : ℚ) := by
              simp only [z, Int.cast_mul, Int.cast_natCast]
          _ = ((y l).num : ℚ) * ((K : ℚ) / ((y l).den : ℚ)) := by
              rw [Nat.cast_div hdvd hden_ne]
          _ = (K : ℚ) * (((y l).num : ℚ) / ((y l).den : ℚ)) := by ring
          _ = (K : ℚ) * y l := by rw [Rat.num_div_den]
      have hsumZ : ∑ l : Fin r, z l • kerBasis π l = 0 := by
        ext i
        have hi0 : T y i = 0 := congrFun hy i
        have hiQ : (((∑ l : Fin r, z l • kerBasis π l) i : ℤ) : ℚ) = 0 := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
            hz_eq]
          calc ∑ l : Fin r, (K : ℚ) * y l * (kerBasis π l i : ℚ)
              = (K : ℚ) * ∑ l : Fin r, y l * (kerBasis π l i : ℚ) := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun l _ ↦ by ring
            _ = (K : ℚ) * T y i := rfl
            _ = 0 := by rw [hi0, mul_zero]
        exact Int.cast_injective (hiQ.trans Int.cast_zero.symm)
      have hz0 := (linearIndependent_iff'.mp (kerBasis_linearIndependent π)) Finset.univ z hsumZ
      ext l
      have hK_ne : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
      have hq : (K : ℚ) * y l = 0 := by rw [← hz_eq l, hz0 l (Finset.mem_univ l), Int.cast_zero]
      exact (mul_eq_zero.mp hq).resolve_left hK_ne
    obtain ⟨S, hST⟩ := LinearMap.exists_leftInverse_of_injective T hT_ker
    let q : Fin r → Fin d → ℚ := fun l i ↦ S (Pi.single i (1 : ℚ)) l
    have hq_id : ∀ l m : Fin r,
        ∑ i : Fin d, q l i * (kerBasis π m i : ℚ) = if l = m then 1 else 0 := by
      intro l m
      have hm_vec : (fun i : Fin d ↦ (kerBasis π m i : ℚ)) = T (Pi.single m (1 : ℚ)) := by
        ext i; simp [T, Pi.single_apply]
      have hS_single :
          S (fun i : Fin d ↦ (kerBasis π m i : ℚ)) l =
            (Pi.single m (1 : ℚ) : Fin r → ℚ) l := by
        rw [hm_vec]
        exact congrFun (congrArg (fun f ↦ f (Pi.single m (1 : ℚ))) hST) l
      have hdecomp : (fun i : Fin d ↦ (kerBasis π m i : ℚ)) =
          ∑ i : Fin d, (kerBasis π m i : ℚ) • Pi.single i (1 : ℚ) := by
        ext i'
        simp [Finset.sum_apply, Pi.single_apply]
      calc ∑ i : Fin d, q l i * (kerBasis π m i : ℚ)
          = ∑ i : Fin d, (kerBasis π m i : ℚ) * S (Pi.single i (1 : ℚ)) l := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [q]; ring
        _ = (∑ i : Fin d, (kerBasis π m i : ℚ) • S (Pi.single i (1 : ℚ))) l := by
              simp [Finset.sum_apply]
        _ = S (∑ i : Fin d, (kerBasis π m i : ℚ) • Pi.single i (1 : ℚ)) l := by
              rw [map_sum S]; simp [map_smul]
        _ = S (fun i : Fin d ↦ (kerBasis π m i : ℚ)) l := by rw [← hdecomp]
        _ = (Pi.single m (1 : ℚ) : Fin r → ℚ) l := hS_single
        _ = if l = m then 1 else 0 := by simp [Pi.single_apply]
    let Δ : ℕ := ∏ p : Fin r × Fin d, (q p.1 p.2).den
    have hΔ_pos : 0 < Δ := Finset.prod_pos fun p _ ↦ (q p.1 p.2).pos
    let a : Fin r → Fin d → ℤ := fun l i ↦
      (q l i).num * ((Δ / (q l i).den : ℕ) : ℤ)
    have ha_cast : ∀ l i, (a l i : ℚ) = (Δ : ℚ) * q l i := by
      intro l i
      have hdvd : (q l i).den ∣ Δ := Finset.dvd_prod_of_mem _ (Finset.mem_univ (l, i))
      have hden_ne : ((q l i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q l i).den_nz
      calc (a l i : ℚ) = ((q l i).num : ℚ) * ((Δ / (q l i).den : ℕ) : ℚ) := by
            simp only [a, Int.cast_mul, Int.cast_natCast]
        _ = ((q l i).num : ℚ) * ((Δ : ℚ) / ((q l i).den : ℚ)) := by
            rw [Nat.cast_div hdvd hden_ne]
        _ = (Δ : ℚ) * (((q l i).num : ℚ) / ((q l i).den : ℚ)) := by ring
        _ = (Δ : ℚ) * q l i := by rw [Rat.num_div_den (q l i)]
    have ha_id : ∀ l m : Fin r,
        ∑ i : Fin d, a l i * kerBasis π m i = if l = m then (Δ : ℤ) else 0 := by
      intro l m
      have hQ : ((∑ i : Fin d, a l i * kerBasis π m i : ℤ) : ℚ) =
          (((if l = m then (Δ : ℤ) else 0 : ℤ) : ℚ)) := by
        simp only [Int.cast_sum, Int.cast_mul, ha_cast]
        calc ∑ i : Fin d, (Δ : ℚ) * q l i * (kerBasis π m i : ℚ)
            = (Δ : ℚ) * ∑ i : Fin d, q l i * (kerBasis π m i : ℚ) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (Δ : ℚ) * (if l = m then 1 else 0) := by rw [hq_id l m]
          _ = ((if l = m then (Δ : ℤ) else 0 : ℤ) : ℚ) := by split_ifs <;> simp
      exact Int.cast_injective hQ
    have hcoord : ∀ i : Fin d,
        (w i : ZRing d M') = ∑ m : Fin r, c m * (kerBasis π m i : ZRing d M') := by
      intro i
      have hi := congrArg (fun v ↦ zvecEquiv hM v i) hc
      rw [zvecEquiv_castVec hM, zvecEquiv_finset_sum hM] at hi
      refine hi.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
      rw [zvecEquiv_zvecSmul hM, zvecEquiv_castVec hM]
    have hc_int : ∀ l : Fin r, ∃ z : ℤ, c l = (z : ZRing d M') := by
      intro l
      let A : ℤ := ∑ i : Fin d, a l i * w i
      have hmul : (A : ZRing d M') = (Δ : ZRing d M') * c l := by
        have h1 : (A : ZRing d M') =
            ∑ i : Fin d, (a l i : ZRing d M') * (w i : ZRing d M') := by
          simp only [A, Int.cast_sum, Int.cast_mul]
        rw [h1]
        simp_rw [hcoord, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hswap : ∀ m : Fin r,
            ∑ i : Fin d, (a l i : ZRing d M') * (c m * (kerBasis π m i : ZRing d M')) =
              c m * (((if l = m then (Δ : ℤ) else 0 : ℤ) : ZRing d M')) := by
          intro m
          have hcm :
              ∑ i : Fin d, (a l i : ZRing d M') * (c m * (kerBasis π m i : ZRing d M')) =
                c m * ∑ i : Fin d, (a l i : ZRing d M') * (kerBasis π m i : ZRing d M') := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
          rw [hcm]
          simp_rw [← Int.cast_mul]
          rw [← Int.cast_sum, ha_id l m]
        simp_rw [hswap]
        simp [mul_comm]
      obtain ⟨hz, _⟩ := zring_dvd_of_int_mul hM hΔ_pos hmul
      exact ⟨A / (Δ : ℤ), hz⟩
    choose z hz using hc_int
    have hw_cast : castVec hM w = castVec hM (∑ l : Fin r, z l • kerBasis π l) := by
      rw [hc, map_sum (castVec hM)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hz l, map_zsmul (castVec hM), zsmul_eq_zvecSmul hM]
    have hw_eq := castVec_injective hM hw_cast
    rw [hw_eq, map_sum π]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [map_zsmul π, AddMonoidHom.mem_ker.mp (kerBasis_mem π l), smul_zero]
  · intro hw
    obtain ⟨z, hz⟩ := kerBasis_span π (AddMonoidHom.mem_ker.mpr hw)
    rw [hz, map_sum (castVec hM), map_sum (piM hM)]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [map_zsmul (castVec hM), map_zsmul (piM hM), piM_kerBasis hM l, smul_zero]

end IntegerArithmeticAndKernel

/-! ### Internal Induction Closure and `N`-Scaling Injectivity -/

section InternalInduction

private lemma neg_one_zvecSmul {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (u : ZVec d M') :
    let _ : CommRing (ZRing d M') := zringCommRing hM
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    zvecSmul hM (-1 : ZRing d M') u = -u := by
  intro _ _
  apply eq_neg_of_add_eq_zero_left
  calc zvecSmul hM (-1 : ZRing d M') u + u
      = zvecSmul hM (-1 : ZRing d M') u + zvecSmul hM (1 : ZRing d M') u := by
          rw [one_zvecSmul hM]
    _ = zvecSmul hM (-1 + 1 : ZRing d M') u := (add_zvecSmul hM (-1) 1 u).symm
    _ = zvecSmul hM 0 u := by rw [neg_add_cancel]
    _ = 0 := zero_zvecSmul hM u

theorem InternalZSet.add_zvecSmul_mem_of_step {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (S : InternalZSet d M') (u : ZVec d M')
    (hstep : let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
      ∀ v ∈ S.carrier, v + u ∈ S.carrier ∧ v - u ∈ S.carrier) :
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    let _ : CommRing (ZRing d M') := zringCommRing hM
    ∀ v ∈ S.carrier, ∀ c : ZRing d M', v + zvecSmul hM c u ∈ S.carrier := by
  intro _ _ v hv c
  let _ : LinearOrder (ZRing d M') := zringLinearOrder hM
  let _ : IsStrictOrderedRing (ZRing d M') := zringIsStrictOrderedRing hM
  let xs : Fin 3 → M' := ![S.rep, v.val, u.val]
  have hx0 : xs 0 = S.rep := rfl
  have hx1 : xs 1 = v.val := rfl
  have hx2 : xs 2 = u.val := rfl
  let φPos : (TilingLang d).BoundedFormula Empty 4 :=
    memZSetF (vecAddT bv1 (vecSmulT bv3 bv2)) bv0
  have hPos_iff : ∀ m : ZRing d M',
      φPos.Realize Empty.elim (Fin.snoc xs m.val) ↔ v + zvecSmul hM m u ∈ S.carrier := by
    intro m
    let w : Empty ⊕ Fin 4 → M' := Sum.elim Empty.elim (Fin.snoc xs m.val)
    have hb0 : (bv0 (d := d) (n := 3)).realize w = S.rep :=
      (Fin.snoc_castSucc (α := fun _ ↦ M') m.val xs 0).trans hx0
    have hb1 : (bv1 (d := d) (n := 2)).realize w = v.val :=
      (Fin.snoc_castSucc (α := fun _ ↦ M') m.val xs 1).trans hx1
    have hb2 : (bv2 (d := d) (n := 1)).realize w = u.val :=
      (Fin.snoc_castSucc (α := fun _ ↦ M') m.val xs 2).trans hx2
    have hb3 : (bv3 (d := d) (n := 0)).realize w = m.val :=
      Fin.snoc_last (α := fun _ ↦ M') m.val xs
    have hsm : (vecSmulT (d := d) bv3 bv2).realize w = (zvecSmul hM m u).val :=
      realize_vecSmulT hM w bv3 bv2 m u hb3 hb2
    have hadd : (vecAddT (d := d) bv1 (vecSmulT bv3 bv2)).realize w =
        (v + zvecSmul hM m u).val :=
      realize_vecAddT hM w bv1 (vecSmulT bv3 bv2) v (zvecSmul hM m u) hb1 hsm
    exact realize_memZSetF_iff Empty.elim (Fin.snoc xs m.val) _ bv0 (v + zvecSmul hM m u) S
      hadd hb0
  have hPos : ∀ m : ZRing d M', (0 : ZRing d M') ≤ m → v + zvecSmul hM m u ∈ S.carrier := by
    intro m hm0
    refine (hPos_iff m).mp (zring_ind hM φPos xs ?_ (fun m' _ hm' ↦ ?_) m hm0)
    · rw [hPos_iff, zero_zvecSmul hM, add_zero]
      exact hv
    · rw [hPos_iff] at hm' ⊢
      rw [add_zvecSmul hM m' 1 u, one_zvecSmul hM, ← add_assoc]
      exact (hstep _ hm').1
  let φNeg : (TilingLang d).BoundedFormula Empty 4 :=
    memZSetF (vecAddT bv1 (vecSmulT (negIntT bv3) bv2)) bv0
  have hNeg_iff : ∀ m : ZRing d M',
      φNeg.Realize Empty.elim (Fin.snoc xs m.val) ↔ v + zvecSmul hM (-m) u ∈ S.carrier := by
    intro m
    let w : Empty ⊕ Fin 4 → M' := Sum.elim Empty.elim (Fin.snoc xs m.val)
    have hb0 : (bv0 (d := d) (n := 3)).realize w = S.rep :=
      (Fin.snoc_castSucc (α := fun _ ↦ M') m.val xs 0).trans hx0
    have hb1 : (bv1 (d := d) (n := 2)).realize w = v.val :=
      (Fin.snoc_castSucc (α := fun _ ↦ M') m.val xs 1).trans hx1
    have hb2 : (bv2 (d := d) (n := 1)).realize w = u.val :=
      (Fin.snoc_castSucc (α := fun _ ↦ M') m.val xs 2).trans hx2
    have hb3 : (bv3 (d := d) (n := 0)).realize w = m.val :=
      Fin.snoc_last (α := fun _ ↦ M') m.val xs
    have hneg : (negIntT (d := d) bv3).realize w = (-m).val :=
      realize_negIntT_val hM w bv3 m hb3
    have hsm : (vecSmulT (d := d) (negIntT bv3) bv2).realize w = (zvecSmul hM (-m) u).val :=
      realize_vecSmulT hM w (negIntT bv3) bv2 (-m) u hneg hb2
    have hadd : (vecAddT (d := d) bv1 (vecSmulT (negIntT bv3) bv2)).realize w =
        (v + zvecSmul hM (-m) u).val :=
      realize_vecAddT hM w bv1 _ v (zvecSmul hM (-m) u) hb1 hsm
    exact realize_memZSetF_iff Empty.elim (Fin.snoc xs m.val) _ bv0 (v + zvecSmul hM (-m) u) S
      hadd hb0
  have hNeg : ∀ m : ZRing d M', (0 : ZRing d M') ≤ m → v + zvecSmul hM (-m) u ∈ S.carrier := by
    intro m hm0
    refine (hNeg_iff m).mp (zring_ind hM φNeg xs ?_ (fun m' _ hm' ↦ ?_) m hm0)
    · rw [hNeg_iff, neg_zero, zero_zvecSmul hM, add_zero]
      exact hv
    · rw [hNeg_iff] at hm' ⊢
      have hsub : -(m' + 1) = -m' + (-1 : ZRing d M') := by ring
      rw [hsub, add_zvecSmul hM (-m') (-1) u, neg_one_zvecSmul hM, ← add_assoc, ← sub_eq_add_neg]
      exact (hstep _ hm').2
  rcases le_total (0 : ZRing d M') c with hc | hc
  · exact hPos c hc
  · have hc' : v + zvecSmul hM (-(-c)) u ∈ S.carrier := hNeg (-c) (neg_nonneg.mpr hc)
    rwa [neg_neg] at hc'

private lemma add_finset_sum_mem_of_step {M ι : Type*} [AddCommMonoid M]
    (A : Set M) (f : ι → M) (s : Finset ι)
    (hstep : ∀ i ∈ s, ∀ v ∈ A, v + f i ∈ A) :
    ∀ v ∈ A, v + ∑ i ∈ s, f i ∈ A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro v hv
    simpa using hv
  | @insert a s ha ih =>
    intro v hv
    rw [Finset.sum_insert ha, ← add_assoc]
    exact ih (fun i hi ↦ hstep i (Finset.mem_insert_of_mem hi))
      (v + f a) (hstep a (Finset.mem_insert_self a s) v hv)

theorem nsmul_zvec_eq_zvecSmul {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (N : ℕ) (v : ZVec d M') :
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    let _ : CommRing (ZRing d M') := zringCommRing hM
    N • v = zvecSmul hM (N : ZRing d M') v := by
  intro _ _
  have h1 : N • v = (N : ℤ) • v := (natCast_zsmul v N).symm
  rw [h1, zsmul_eq_zvecSmul hM]
  simp only [Int.cast_natCast]

theorem nsmul_zvec_injective {d : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    {N : ℕ} (hN : 0 < N) :
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    Injective (fun v : ZVec d M' ↦ N • v) := by
  intro _ u v huv
  let _ : CommRing (ZRing d M') := zringCommRing hM
  let _ : LinearOrder (ZRing d M') := zringLinearOrder hM
  let _ : IsStrictOrderedRing (ZRing d M') := zringIsStrictOrderedRing hM
  apply (zvecEquiv hM).injective
  funext i
  have huv' : zvecSmul hM (N : ZRing d M') u = zvecSmul hM (N : ZRing d M') v := by
    simpa only [nsmul_zvec_eq_zvecSmul hM] using huv
  have hi := congrArg (fun x ↦ zvecEquiv hM x i) huv'
  simp only [zvecEquiv_zvecSmul hM] at hi
  have hNpos : (0 : ZRing d M') < (N : ZRing d M') := by exact_mod_cast hN
  exact mul_left_cancel₀ hNpos.ne' hi

end InternalInduction

/-! ### Internal Lemma 2.1(a), (b), and (c) in `ZVec d M'` -/

section InternalRigidTiles

theorem castVec_T_fundamentalDomain {d s : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (R : RigidTileSystem d s π.ker) :
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    IsFundamentalDomain (castVec hM '' (R.T : Set (Fin d → ℤ)))
      (scaleSubgroup R.N (⊤ : AddSubgroup (ZVec d M'))) := by
  intro _
  let _ : CommRing (ZRing d M') := zringCommRing hM
  let _ : LinearOrder (ZRing d M') := zringLinearOrder hM
  let _ : IsStrictOrderedRing (ZRing d M') := zringIsStrictOrderedRing hM
  have hT_std : IsFundamentalDomain (R.T : Set (Fin d → ℤ))
      (scaleSubgroup R.N (⊤ : AddSubgroup (Fin d → ℤ))) := by
    have hmem : (fun _ : Fin 1 ↦
        (scaleSubgroup R.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ))) ∈
        TileZero (fun _ : Fin 1 ↦ (R.T : Set (Fin d → ℤ))) Set.univ := by
      rw [R.tileZero_T_eq]; exact Set.mem_singleton _
    rw [mem_tileZero_iff, mem_tile_iff] at hmem
    have h0 := hmem.1.1 0
    have hunion := hmem.1.2.2
    simp only [Set.iUnion_const] at hunion
    rw [isFundamentalDomain_def]
    rwa [hunion] at h0
  rw [isFundamentalDomain_def, isDirectSum_iff]
  refine ⟨fun _ _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨v₁, -, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ _ ⟨v₂, -, rfl⟩ heq
    have hsub : ((R.N : ℕ) • (v₁ - v₂) : ZVec d M') = castVec hM (t₂ - t₁) := by
      rw [smul_sub, map_sub (castVec hM), sub_eq_sub_iff_add_eq_add]
      calc (R.N : ℕ) • v₁ + castVec hM t₁ = castVec hM t₁ + nsmulAddMonoidHom R.N v₁ :=
            add_comm _ _
        _ = castVec hM t₂ + nsmulAddMonoidHom R.N v₂ := heq
        _ = castVec hM t₂ + (R.N : ℕ) • v₂ := rfl
    have hcoord : ∀ i : Fin d, ∃ q : ℤ,
        zvecEquiv hM (v₁ - v₂) i = (q : ZRing d M') ∧ t₂ i - t₁ i = (R.N : ℤ) * q := by
      intro i
      have hi := congrArg (fun x ↦ zvecEquiv hM x i) hsub
      rw [nsmul_zvec_eq_zvecSmul hM, zvecEquiv_zvecSmul hM, zvecEquiv_castVec hM] at hi
      obtain ⟨hq, hdvd⟩ := zring_dvd_of_int_mul hM R.N_pos hi.symm
      exact ⟨(t₂ i - t₁ i) / (R.N : ℤ), hq, (Int.mul_ediv_cancel' hdvd).symm⟩
    choose q hq_eq hq_mul using hcoord
    have hv_eq : v₁ - v₂ = castVec hM q := by
      apply (zvecEquiv hM).injective
      funext i
      rw [hq_eq i, zvecEquiv_castVec hM]
    have ht_eq : t₁ + (R.N : ℕ) • q = t₂ + (0 : Fin d → ℤ) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, add_zero]
      simp only [nsmul_eq_mul]
      linarith [hq_mul i]
    have ht12 := ((isDirectSum_iff.mp hT_std).2.1 t₁ ht₁ ((R.N : ℕ) • q) ⟨q, trivial, rfl⟩
      t₂ ht₂ 0 (scaleSubgroup R.N ⊤).zero_mem ht_eq).1
    subst ht12
    have h0 : (R.N : ℕ) • (v₁ - v₂) = 0 := by rw [hsub, sub_self, map_zero (castVec hM)]
    rw [smul_sub, sub_eq_zero] at h0
    exact ⟨rfl, h0⟩
  · intro x _
    have hNposM : (0 : ZRing d M') < (R.N : ZRing d M') := by exact_mod_cast R.N_pos
    have hcoord : ∀ i : Fin d, ∃ q : ZRing d M', ∃ r : ℕ,
        r < R.N ∧ zvecEquiv hM x i = (R.N : ZRing d M') * q + (r : ZRing d M') := by
      intro i
      obtain ⟨q, r, hqr, hr0, hrN⟩ := zring_euclid hM (zvecEquiv hM x i) (R.N : ZRing d M') hNposM
      obtain ⟨rn, hrn, rfl⟩ := zring_exists_nat_lt hM R.N r hr0 hrN
      exact ⟨q, rn, hrn, hqr⟩
    choose q rn _ hqr using hcoord
    let q_vec : ZVec d M' := (zvecEquiv hM).symm q
    let r_vec : Fin d → ℤ := fun i ↦ (rn i : ℤ)
    have hx_split : x = castVec hM r_vec + R.N • q_vec := by
      apply (zvecEquiv hM).injective
      funext i
      rw [zvecEquiv_add hM, zvecEquiv_castVec hM, nsmul_zvec_eq_zvecSmul hM,
        zvecEquiv_zvecSmul hM, Equiv.apply_symm_apply, hqr i, add_comm]
      simp [r_vec]
    obtain ⟨t, ht, _, ⟨z, -, rfl⟩, htz⟩ :=
      (isDirectSum_iff.mp hT_std).2.2 r_vec (Set.mem_univ r_vec)
    refine ⟨castVec hM t, ⟨t, ht, rfl⟩, R.N • (castVec hM z + q_vec),
      ⟨castVec hM z + q_vec, trivial, rfl⟩, ?_⟩
    rw [hx_split, ← htz, map_add (castVec hM), smul_add, add_assoc]
    congr 1
    rw [nsmulAddMonoidHom_apply, map_nsmul (castVec hM)]

/-- Internal Lemma 2.1(a): if `C : InternalZSet d M'` belongs to
$\mathrm{Tile}_0(\iota(T); ZVec\,d\,M')$, then $C = N \cdot ZVec\,d\,M'$. -/
theorem castVec_T_isDirectSum {d s : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (R : RigidTileSystem d s π.ker) (C : InternalZSet d M')
    (hC : let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
      (fun _ : Fin 1 ↦ C.carrier) ∈
        TileZero (fun _ : Fin 1 ↦ castVec hM '' (R.T : Set (Fin d → ℤ))) Set.univ) :
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    C.carrier = (scaleSubgroup R.N (⊤ : AddSubgroup (ZVec d M')) : Set (ZVec d M')) := by
  intro _
  let _ : CommRing (ZRing d M') := zringCommRing hM
  have hT_fd : IsFundamentalDomain (R.T : Set (Fin d → ℤ))
      (scaleSubgroup R.N (⊤ : AddSubgroup (Fin d → ℤ))) := by
    have hmem : (fun _ : Fin 1 ↦
        (scaleSubgroup R.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ))) ∈
        TileZero (fun _ : Fin 1 ↦ (R.T : Set (Fin d → ℤ))) Set.univ := by
      rw [R.tileZero_T_eq]; exact Set.mem_singleton _
    rw [mem_tileZero_iff, mem_tile_iff] at hmem
    have h0 := hmem.1.1 0
    have hunion := hmem.1.2.2
    simp only [Set.iUnion_const] at hunion
    rw [isFundamentalDomain_def]
    rwa [hunion] at h0
  have hC' := hC
  rw [mem_tileZero_iff, mem_tile_iff] at hC'
  have h0C : (0 : ZVec d M') ∈ C.carrier := by
    have h0 := hC'.2.2
    rw [Set.mem_iUnion, Fin.exists_fin_one] at h0
    exact h0
  have hunivC : castVec hM '' (R.T : Set (Fin d → ℤ)) + C.carrier = Set.univ := by
    have hu := hC'.1.2.2
    rwa [Set.iUnion_const] at hu
  have hdsC : IsDirectSum (castVec hM '' (R.T : Set (Fin d → ℤ))) C.carrier Set.univ := by
    rw [← hunivC]; exact hC'.1.1 0
  have hloc : ∀ v ∈ C.carrier,
      { u : Fin d → ℤ | v + castVec hM u ∈ C.carrier } =
        (scaleSubgroup R.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
    intro v hv
    let C_loc : Set (Fin d → ℤ) := { u : Fin d → ℤ | v + castVec hM u ∈ C.carrier }
    have htile : (fun _ : Fin 1 ↦ C_loc) ∈
        TileZero (fun _ : Fin 1 ↦ (R.T : Set (Fin d → ℤ))) Set.univ := by
      rw [mem_tileZero_iff, mem_tile_iff]
      refine ⟨⟨fun _ ↦ isDirectSum_add_iff.mpr ?_, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
        ?_⟩, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩
      · intro t₁ ht₁ u₁ hu₁ t₂ ht₂ u₂ hu₂ heq
        have heqM : castVec hM t₁ + (v + castVec hM u₁) =
            castVec hM t₂ + (v + castVec hM u₂) := by
          calc castVec hM t₁ + (v + castVec hM u₁) = v + castVec hM (t₁ + u₁) := by
                rw [map_add (castVec hM)]; abel
            _ = v + castVec hM (t₂ + u₂) := by rw [heq]
            _ = castVec hM t₂ + (v + castVec hM u₂) := by
                rw [map_add (castVec hM)]; abel
        obtain ⟨ht, hu⟩ := (isDirectSum_iff.mp hdsC).2.1
          (castVec hM t₁) ⟨t₁, ht₁, rfl⟩ (v + castVec hM u₁) hu₁
          (castVec hM t₂) ⟨t₂, ht₂, rfl⟩ (v + castVec hM u₂) hu₂ heqM
        exact ⟨castVec_injective hM ht, castVec_injective hM (add_left_cancel hu)⟩
      · ext z
        simp only [Set.iUnion_const, Set.mem_univ, iff_true]
        obtain ⟨_, ⟨t, ht, rfl⟩, c, hc, htc⟩ :=
          (isDirectSum_iff.mp hdsC).2.2 (v + castVec hM z) (Set.mem_univ _)
        refine ⟨t, ht, z - t, ?_, add_sub_cancel t z⟩
        change v + castVec hM (z - t) ∈ C.carrier
        rw [map_sub (castVec hM)]
        have hc_eq : v + (castVec hM z - castVec hM t) = c := by
          calc v + (castVec hM z - castVec hM t)
              = (v + castVec hM z) - castVec hM t := by abel
            _ = (castVec hM t + c) - castVec hM t := by rw [← htc]
            _ = c := by abel
        rwa [hc_eq]
      · rw [Set.mem_iUnion, Fin.exists_fin_one]
        change v + castVec hM 0 ∈ C.carrier
        simpa [map_zero (castVec hM)] using hv
    rw [R.tileZero_T_eq, Set.mem_singleton_iff] at htile
    exact congrFun htile 0
  have hperN : ∀ v ∈ C.carrier, ∀ w : ZVec d M',
      v + zvecSmul hM (R.N : ZRing d M') w ∈ C.carrier := by
    intro v hv w
    have hstep_i : ∀ i : Fin d, ∀ v' ∈ C.carrier,
        v' + zvecSmul hM (R.N : ZRing d M') (castVec hM (Pi.single i 1)) ∈ C.carrier ∧
        v' - zvecSmul hM (R.N : ZRing d M') (castVec hM (Pi.single i 1)) ∈ C.carrier := by
      intro i v' hv'
      have hloc_v' := hloc v' hv'
      have hpos_std : (R.N : ℤ) • Pi.single i (1 : ℤ) ∈
          (scaleSubgroup R.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) :=
        ⟨Pi.single i 1, trivial, by simp [nsmulAddMonoidHom_apply]⟩
      have hneg_std : (-((R.N : ℤ) • Pi.single i (1 : ℤ))) ∈
          (scaleSubgroup R.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) :=
        (scaleSubgroup R.N ⊤).neg_mem hpos_std
      rw [← hloc_v'] at hpos_std hneg_std
      have hcast_pos : castVec hM ((R.N : ℤ) • Pi.single i (1 : ℤ)) =
          zvecSmul hM (R.N : ZRing d M') (castVec hM (Pi.single i 1)) := by
        rw [map_zsmul (castVec hM), zsmul_eq_zvecSmul hM, Int.cast_natCast]
      have hcast_neg : castVec hM (-((R.N : ℤ) • Pi.single i (1 : ℤ))) =
          -zvecSmul hM (R.N : ZRing d M') (castVec hM (Pi.single i 1)) := by
        rw [map_neg (castVec hM), hcast_pos]
      refine ⟨?_, ?_⟩
      · change v' + castVec hM ((R.N : ℤ) • Pi.single i (1 : ℤ)) ∈ C.carrier at hpos_std
        rwa [hcast_pos] at hpos_std
      · change v' + castVec hM (-((R.N : ℤ) • Pi.single i (1 : ℤ))) ∈ C.carrier at hneg_std
        rw [hcast_neg, ← sub_eq_add_neg] at hneg_std
        exact hneg_std
    have hw_decomp : zvecSmul hM (R.N : ZRing d M') w =
        ∑ i : Fin d, zvecSmul hM (zvecEquiv hM w i)
          (zvecSmul hM (R.N : ZRing d M') (castVec hM (Pi.single i 1))) := by
      apply (zvecEquiv hM).injective
      funext j
      rw [zvecEquiv_zvecSmul hM, zvecEquiv_finset_sum hM]
      simp_rw [zvecEquiv_zvecSmul hM, zvecEquiv_castVec hM, Pi.single_apply]
      simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    rw [hw_decomp]
    refine add_finset_sum_mem_of_step C.carrier _ Finset.univ (fun i _ v' hv' ↦ ?_) v hv
    exact InternalZSet.add_zvecSmul_mem_of_step hM C _ (hstep_i i) v' hv' (zvecEquiv hM w i)
  ext x
  constructor
  · intro hx
    obtain ⟨_, ⟨t, ht, rfl⟩, _, ⟨z, -, rfl⟩, htz⟩ :=
      (isDirectSum_iff.mp (castVec_T_fundamentalDomain hM R)).2.2 x (Set.mem_univ x)
    have ht_mem : castVec hM t ∈ C.carrier := by
      have hz' := hperN x hx (-z)
      have hxeq : x + zvecSmul hM (R.N : ZRing d M') (-z) = castVec hM t := by
        rw [← htz, nsmulAddMonoidHom_apply, ← nsmul_zvec_eq_zvecSmul hM, smul_neg, add_assoc,
          add_neg_cancel, add_zero]
      rwa [hxeq] at hz'
    have ht_std : t ∈ (scaleSubgroup R.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
      rw [← hloc 0 h0C]
      change 0 + castVec hM t ∈ C.carrier
      rwa [zero_add]
    have ht_eq0 : t = 0 := by
      have huniq := (isDirectSum_iff.mp hT_fd).2.1 t ht 0 (scaleSubgroup R.N ⊤).zero_mem
        0 R.zero_mem_T t ht_std (by abel)
      exact huniq.1
    rw [ht_eq0, map_zero (castVec hM), zero_add] at htz
    rw [← htz]
    exact ⟨z, trivial, rfl⟩
  · rintro ⟨w, -, rfl⟩
    have h0w := hperN 0 h0C w
    rw [zero_add, ← nsmul_zvec_eq_zvecSmul hM] at h0w
    exact h0w

theorem castVec_directSum_T_tuple_eq {d s : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (R : RigidTileSystem d s π.ker) (j : Fin s) :
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    let _ : AddCommGroup (Grp d M') := grpAddCommGroup hM
    IsDirectSum (castVec hM '' (R.T_tuple j : Set (Fin d → ℤ)))
      (scaleSubgroup R.N (piM hM).ker : Set (ZVec d M'))
      ((castVec hM '' (R.T : Set (Fin d → ℤ))) +
        (scaleSubgroup R.N (piM hM).ker : Set (ZVec d M'))) := by
  intro _ _
  let _ : CommRing (ZRing d M') := zringCommRing hM
  have hR := R.directSum_T_tuple_eq j
  have hRc := isDirectSum_iff.mp hR
  rw [isDirectSum_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨tj, htj, rfl⟩ _ ⟨l, hl, rfl⟩
    obtain ⟨t, ht, _, ⟨u, hu, rfl⟩, htu⟩ := hRc.1 tj htj 0 (scaleSubgroup R.N π.ker).zero_mem
    rw [add_zero] at htu
    have hcast : castVec hM tj = castVec hM t + R.N • castVec hM u := by
      rw [← htu, map_add (castVec hM), nsmulAddMonoidHom_apply, map_nsmul (castVec hM)]
    have hu_ker : castVec hM u ∈ (piM hM).ker := by
      rw [AddMonoidHom.mem_ker, ← (piM hM).map_zero, ← map_zero (castVec hM),
        piM_castVec_eq_iff hM, map_zero]
      exact AddMonoidHom.mem_ker.mp hu
    refine ⟨castVec hM t, ⟨t, ht, rfl⟩, R.N • (castVec hM u + l),
      ⟨castVec hM u + l, (piM hM).ker.add_mem hu_ker hl, rfl⟩, ?_⟩
    dsimp only
    rw [smul_add, ← add_assoc, ← hcast]
    rfl
  · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨l₁, hl₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ _ ⟨l₂, hl₂, rfl⟩ heq
    have hsub : ((R.N : ℕ) • (l₂ - l₁) : ZVec d M') = castVec hM (t₁ - t₂) := by
      rw [smul_sub, map_sub (castVec hM), sub_eq_sub_iff_add_eq_add]
      calc (R.N : ℕ) • l₂ + castVec hM t₂ = castVec hM t₂ + nsmulAddMonoidHom R.N l₂ :=
            add_comm _ _
        _ = castVec hM t₁ + nsmulAddMonoidHom R.N l₁ := heq.symm
        _ = castVec hM t₁ + (R.N : ℕ) • l₁ := rfl
    have hcoord : ∀ i : Fin d, ∃ q : ℤ,
        zvecEquiv hM (l₂ - l₁) i = (q : ZRing d M') ∧ t₁ i - t₂ i = (R.N : ℤ) * q := by
      intro i
      have hi := congrArg (fun x ↦ zvecEquiv hM x i) hsub
      rw [nsmul_zvec_eq_zvecSmul hM, zvecEquiv_zvecSmul hM, zvecEquiv_castVec hM] at hi
      obtain ⟨hq, hdvd⟩ := zring_dvd_of_int_mul hM R.N_pos hi.symm
      exact ⟨(t₁ i - t₂ i) / (R.N : ℤ), hq, (Int.mul_ediv_cancel' hdvd).symm⟩
    choose q hq_eq hq_mul using hcoord
    have hl_eq : l₂ - l₁ = castVec hM q := by
      apply (zvecEquiv hM).injective
      funext i
      rw [hq_eq i, zvecEquiv_castVec hM]
    have hq_ker : q ∈ π.ker := by
      rw [AddMonoidHom.mem_ker, ← map_zero π, ← piM_castVec_eq_iff hM, map_zero (castVec hM),
        map_zero (piM hM), ← hl_eq]
      exact AddMonoidHom.mem_ker.mp ((piM hM).ker.sub_mem hl₂ hl₁)
    have ht_eq : t₁ + (0 : Fin d → ℤ) = t₂ + (R.N : ℕ) • q := by
      ext i
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, Pi.smul_apply]
      simp only [nsmul_eq_mul]
      linarith [hq_mul i]
    have ht12 := (hRc.2.1 t₁ ht₁ 0 (scaleSubgroup R.N π.ker).zero_mem t₂ ht₂
      ((R.N : ℕ) • q) ⟨q, hq_ker, rfl⟩ ht_eq).1
    subst ht12
    have h0 : (R.N : ℕ) • (l₂ - l₁) = 0 := by rw [hsub, sub_self, map_zero (castVec hM)]
    rw [smul_sub, sub_eq_zero] at h0
    exact ⟨rfl, h0.symm⟩
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
    obtain ⟨tj, htj, _, ⟨u, hu, rfl⟩, htu⟩ := hRc.2.2 (t + 0)
      ⟨t, ht, 0, (scaleSubgroup R.N π.ker).zero_mem, rfl⟩
    rw [add_zero] at htu
    have hcast : castVec hM t = castVec hM tj + R.N • castVec hM u := by
      rw [← htu, map_add (castVec hM), nsmulAddMonoidHom_apply, map_nsmul (castVec hM)]
    have hu_ker : castVec hM u ∈ (piM hM).ker := by
      rw [AddMonoidHom.mem_ker, ← (piM hM).map_zero, ← map_zero (castVec hM),
        piM_castVec_eq_iff hM, map_zero]
      exact AddMonoidHom.mem_ker.mp hu
    refine ⟨castVec hM tj, ⟨tj, htj, rfl⟩, R.N • (castVec hM u + l),
      ⟨castVec hM u + l, (piM hM).ker.add_mem hu_ker hl, rfl⟩, ?_⟩
    dsimp only
    rw [smul_add, ← add_assoc, ← hcast]
    rfl

theorem castVec_directSum_T_ker {d s : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (R : RigidTileSystem d s π.ker) :
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    let _ : AddCommGroup (Grp d M') := grpAddCommGroup hM
    IsDirectSum (castVec hM '' (R.T : Set (Fin d → ℤ)))
      (scaleSubgroup R.N (piM hM).ker : Set (ZVec d M'))
      ((castVec hM '' (R.T : Set (Fin d → ℤ))) +
        (scaleSubgroup R.N (piM hM).ker : Set (ZVec d M'))) := by
  intro _ _
  have hfd := (isDirectSum_iff.mp (castVec_T_fundamentalDomain hM R)).2.1
  rw [isDirectSum_add_iff]
  rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨l₁, _, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ _ ⟨l₂, _, rfl⟩ heq
  exact hfd (castVec hM t₁) ⟨t₁, ht₁, rfl⟩ (nsmulAddMonoidHom R.N l₁) ⟨l₁, trivial, rfl⟩
    (castVec hM t₂) ⟨t₂, ht₂, rfl⟩ (nsmulAddMonoidHom R.N l₂) ⟨l₂, trivial, rfl⟩ heq

/-- Internal Lemma 2.1(c): an internal tuple `C_tilde : Fin s → InternalZSet d M'` belongs to
$\mathrm{Tile}_0(\iota(T_1), \dots, \iota(T_s); ZVec\,d\,M')$ if and only if
$\biguplus_{j=1}^s C_{\tilde, j} = N \cdot ZVec\,d\,M'$ and each $C_{\tilde, j}$ is
$N \ker(\pi^{M'})$-periodic. -/
theorem castVec_T_tuple_directSum {d s : ℕ} {Γ : Type*} [AddCommGroup Γ]
    {π : (Fin d → ℤ) →+ Γ} {D : Set (Fin d → ℤ)} {hD : IsFundamentalDomain D π.ker}
    {M' : Type*} [(TilingLang d).Structure M'] (hM : M' ⊨ tilingBaseTheory d π hD)
    (R : RigidTileSystem d s π.ker) (C_tilde : Fin s → InternalZSet d M') :
    let _ : AddCommGroup (ZVec d M') := zvecAddCommGroup hM
    let _ : AddCommGroup (Grp d M') := grpAddCommGroup hM
    (fun j ↦ (C_tilde j).carrier) ∈
        TileZero (fun j ↦ castVec hM '' (R.T_tuple j : Set (Fin d → ℤ))) Set.univ ↔
      Pairwise (Disjoint on fun j ↦ (C_tilde j).carrier) ∧
      (⋃ j, (C_tilde j).carrier) =
        (scaleSubgroup R.N (⊤ : AddSubgroup (ZVec d M')) : Set (ZVec d M')) ∧
      ∀ j, IsSubgroupPeriodic (scaleSubgroup R.N (piM hM).ker) (C_tilde j).carrier := by
  intro _ _
  let _ : CommRing (ZRing d M') := zringCommRing hM
  have h0T : ∀ j : Fin s, (0 : ZVec d M') ∈ castVec hM '' (R.T_tuple j : Set (Fin d → ℤ)) :=
    fun j ↦ ⟨0, R.zero_mem_T_tuple j, map_zero (castVec hM)⟩
  constructor
  · intro hC
    have hC' := hC
    rw [mem_tileZero_iff_of_zero_mem h0T, mem_tile_iff] at hC'
    obtain ⟨⟨hds, hdisj, hunion⟩, h0mem⟩ := hC'
    have hper : ∀ j : Fin s,
        IsSubgroupPeriodic (scaleSubgroup R.N (piM hM).ker) (C_tilde j).carrier := by
      intro j
      have hstep_l : ∀ l : Fin (kerRank π), ∀ v ∈ (C_tilde j).carrier,
          v + zvecSmul hM (R.N : ZRing d M') (castVec hM (kerBasis π l)) ∈ (C_tilde j).carrier ∧
          v - zvecSmul hM (R.N : ZRing d M') (castVec hM (kerBasis π l)) ∈ (C_tilde j).carrier := by
        intro l v hv
        let C_loc : Fin s → Set (Fin d → ℤ) :=
          fun i ↦ { u : Fin d → ℤ | v + castVec hM u ∈ (C_tilde i).carrier }
        have hloc_mem : C_loc ∈
            TileZero (fun i ↦ (R.T_tuple i : Set (Fin d → ℤ))) Set.univ := by
          have h0T_std : ∀ i : Fin s, (0 : Fin d → ℤ) ∈ (R.T_tuple i : Set (Fin d → ℤ)) :=
            R.zero_mem_T_tuple
          rw [mem_tileZero_iff_of_zero_mem h0T_std, mem_tile_iff]
          refine ⟨⟨fun i ↦ isDirectSum_add_iff.mpr ?_, fun i₁ i₂ hi12 ↦ ?_, ?_⟩, ?_⟩
          · intro t₁ ht₁ u₁ hu₁ t₂ ht₂ u₂ hu₂ heq
            have heqM : castVec hM t₁ + (v + castVec hM u₁) =
                castVec hM t₂ + (v + castVec hM u₂) := by
              calc castVec hM t₁ + (v + castVec hM u₁) = v + castVec hM (t₁ + u₁) := by
                    rw [map_add (castVec hM)]; abel
                _ = v + castVec hM (t₂ + u₂) := by rw [heq]
                _ = castVec hM t₂ + (v + castVec hM u₂) := by
                    rw [map_add (castVec hM)]; abel
            obtain ⟨ht, hu⟩ := (isDirectSum_iff.mp (hds i)).2.1
              (castVec hM t₁) ⟨t₁, ht₁, rfl⟩ (v + castVec hM u₁) hu₁
              (castVec hM t₂) ⟨t₂, ht₂, rfl⟩ (v + castVec hM u₂) hu₂ heqM
            exact ⟨castVec_injective hM ht, castVec_injective hM (add_left_cancel hu)⟩
          · rw [Function.onFun, Set.disjoint_left]
            rintro x ⟨t₁, ht₁, u₁, hu₁, rfl⟩ ⟨t₂, ht₂, u₂, hu₂, heq⟩
            have heqM : castVec hM t₁ + (v + castVec hM u₁) =
                castVec hM t₂ + (v + castVec hM u₂) := by
              have heq' : t₁ + u₁ = t₂ + u₂ := heq.symm
              calc castVec hM t₁ + (v + castVec hM u₁) = v + castVec hM (t₁ + u₁) := by
                    rw [map_add (castVec hM)]; abel
                _ = v + castVec hM (t₂ + u₂) := by rw [heq']
                _ = castVec hM t₂ + (v + castVec hM u₂) := by
                    rw [map_add (castVec hM)]; abel
            exact Set.disjoint_left.mp (hdisj hi12)
              ⟨castVec hM t₁, ⟨t₁, ht₁, rfl⟩, v + castVec hM u₁, hu₁, rfl⟩
              ⟨castVec hM t₂, ⟨t₂, ht₂, rfl⟩, v + castVec hM u₂, hu₂, heqM.symm⟩
          · ext z
            simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
            have hz : v + castVec hM z ∈ ⋃ i,
                (castVec hM '' (R.T_tuple i : Set (Fin d → ℤ))) + (C_tilde i).carrier :=
              hunion ▸ Set.mem_univ _
            obtain ⟨_, ⟨i, rfl⟩, _, ⟨t, ht, rfl⟩, c, hc, htc⟩ := hz
            refine ⟨i, t, ht, z - t, ?_, add_sub_cancel t z⟩
            change v + castVec hM (z - t) ∈ (C_tilde i).carrier
            rw [map_sub (castVec hM)]
            have hc_eq : v + (castVec hM z - castVec hM t) = c := by
              calc v + (castVec hM z - castVec hM t)
                  = (v + castVec hM z) - castVec hM t := by abel
                _ = (castVec hM t + c) - castVec hM t := by rw [← htc]
                _ = c := by abel
            rw [hc_eq]
            exact hc
          · refine Set.mem_iUnion.mpr ⟨j, ?_⟩
            change v + castVec hM 0 ∈ (C_tilde j).carrier
            simpa [map_zero (castVec hM)] using hv
        have hper_loc := ((R.mem_tileZero_T_tuple_iff C_loc).mp hloc_mem).2.2 j
        have h0_loc : (0 : Fin d → ℤ) ∈ C_loc j := by
          change v + castVec hM 0 ∈ (C_tilde j).carrier
          simpa [map_zero (castVec hM)] using hv
        have hpos_std : (R.N : ℤ) • kerBasis π l ∈
            (scaleSubgroup R.N π.ker : Set (Fin d → ℤ)) :=
          ⟨kerBasis π l, kerBasis_mem π l, by simp [nsmulAddMonoidHom_apply]⟩
        have hneg_std : (-((R.N : ℤ) • kerBasis π l)) ∈
            (scaleSubgroup R.N π.ker : Set (Fin d → ℤ)) :=
          (scaleSubgroup R.N π.ker).neg_mem hpos_std
        have hpos_mem := hper_loc ((R.N : ℤ) • kerBasis π l) hpos_std 0 h0_loc
        have hneg_mem := hper_loc (-((R.N : ℤ) • kerBasis π l)) hneg_std 0 h0_loc
        rw [zero_add] at hpos_mem hneg_mem
        change v + castVec hM ((R.N : ℤ) • kerBasis π l) ∈ (C_tilde j).carrier at hpos_mem
        change v + castVec hM (-((R.N : ℤ) • kerBasis π l)) ∈ (C_tilde j).carrier at hneg_mem
        have hcast_pos : castVec hM ((R.N : ℤ) • kerBasis π l) =
            zvecSmul hM (R.N : ZRing d M') (castVec hM (kerBasis π l)) := by
          rw [map_zsmul (castVec hM), zsmul_eq_zvecSmul hM, Int.cast_natCast]
        have hcast_neg : castVec hM (-((R.N : ℤ) • kerBasis π l)) =
            -zvecSmul hM (R.N : ZRing d M') (castVec hM (kerBasis π l)) := by
          rw [map_neg (castVec hM), hcast_pos]
        refine ⟨?_, ?_⟩
        · rwa [← hcast_pos]
        · simpa only [sub_eq_add_neg, ← hcast_neg] using hneg_mem
      rintro _ ⟨k, hk, rfl⟩ v hv
      obtain ⟨c, hc⟩ := piM_ker_span hM hk
      have hsum_eq : v + nsmulAddMonoidHom R.N k =
          v + ∑ l : Fin (kerRank π), zvecSmul hM (c l)
            (zvecSmul hM (R.N : ZRing d M') (castVec hM (kerBasis π l))) := by
        congr 1
        rw [nsmulAddMonoidHom_apply, nsmul_zvec_eq_zvecSmul hM, hc]
        apply (zvecEquiv hM).injective
        funext i
        rw [zvecEquiv_zvecSmul hM, zvecEquiv_finset_sum hM, Finset.mul_sum]
        refine Eq.trans (Finset.sum_congr rfl fun l _ ↦ ?_)
          (zvecEquiv_finset_sum hM Finset.univ _ i).symm
        simp only [zvecEquiv_zvecSmul hM]
        ring
      rw [hsum_eq]
      refine add_finset_sum_mem_of_step (C_tilde j).carrier _ Finset.univ (fun l _ v' hv' ↦ ?_) v hv
      exact InternalZSet.add_zvecSmul_mem_of_step hM (C_tilde j) _ (hstep_l l) v' hv' (c l)
    have hC_disj : Pairwise (Disjoint on fun j ↦ (C_tilde j).carrier) := by
      intro i j hij
      refine (hdisj hij).mono ?_ ?_
      · intro x hx
        exact ⟨0, h0T i, x, hx, zero_add x⟩
      · intro x hx
        exact ⟨0, h0T j, x, hx, zero_add x⟩
    have hrep : ∀ j : Fin s,
        IsDirectSum (castVec hM '' (R.T : Set (Fin d → ℤ))) (C_tilde j).carrier
          ((castVec hM '' (R.T : Set (Fin d → ℤ))) + (C_tilde j).carrier) ∧
        (castVec hM '' (R.T_tuple j : Set (Fin d → ℤ))) + (C_tilde j).carrier =
          (castVec hM '' (R.T : Set (Fin d → ℤ))) + (C_tilde j).carrier := by
      intro j
      have hrep_j := (castVec_directSum_T_tuple_eq hM R j).replace_of_periodic
        (castVec_directSum_T_ker hM R) (hper j)
      exact ⟨hrep_j.1.mp (hds j), hrep_j.2⟩
    let φU : (TilingLang d).BoundedFormula Empty (s + 1) :=
      listDisj (List.ofFn fun j : Fin s ↦
        memZSetF (bvTerm (Fin.last s)) (bvTerm j.castSucc))
    obtain ⟨U, hU⟩ := InternalZSet.comp hM φU (fun j ↦ (C_tilde j).rep)
    have hU_eq : U.carrier = ⋃ j, (C_tilde j).carrier := by
      ext x
      rw [hU]
      simp only [φU, realize_listDisj, List.mem_ofFn, Set.mem_iUnion]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, hj⟩
        have hx_m : (memZSetF (d := d) (bvTerm (Fin.last s)) (bvTerm j.castSucc)).Realize
            Empty.elim (Fin.snoc (fun j ↦ (C_tilde j).rep) x.val) ↔
            x ∈ (C_tilde j).carrier :=
          realize_memZSetF_iff Empty.elim _ _ _ x (C_tilde j) (by simp) (by simp)
        exact ⟨j, hx_m.mp hj⟩
      · rintro ⟨j, hj⟩
        refine ⟨_, ⟨j, rfl⟩, ?_⟩
        exact (realize_memZSetF_iff Empty.elim _ _ _ x (C_tilde j) (by simp) (by simp)).mpr hj
    have hU_tile : (fun _ : Fin 1 ↦ U.carrier) ∈
        TileZero (fun _ : Fin 1 ↦ castVec hM '' (R.T : Set (Fin d → ℤ))) Set.univ := by
      rw [mem_tileZero_iff, mem_tile_iff]
      refine ⟨⟨fun _ ↦ isDirectSum_add_iff.mpr ?_, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
        ?_⟩, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩
      · intro x₁ hx₁ u₁ hu₁ x₂ hx₂ u₂ hu₂ heq
        rw [hU_eq, Set.mem_iUnion] at hu₁ hu₂
        obtain ⟨j₁, hj₁⟩ := hu₁
        obtain ⟨j₂, hj₂⟩ := hu₂
        by_cases hj : j₁ = j₂
        · subst hj
          exact (isDirectSum_iff.mp (hrep j₁).1).2.1 x₁ hx₁ u₁ hj₁ x₂ hx₂ u₂ hj₂ heq
        · exfalso
          have hmem₁ : x₁ + u₁ ∈
              (castVec hM '' (R.T_tuple j₁ : Set (Fin d → ℤ))) + (C_tilde j₁).carrier := by
            rw [(hrep j₁).2]
            exact ⟨x₁, hx₁, u₁, hj₁, rfl⟩
          have hmem₂ : x₂ + u₂ ∈
              (castVec hM '' (R.T_tuple j₂ : Set (Fin d → ℤ))) + (C_tilde j₂).carrier := by
            rw [(hrep j₂).2]
            exact ⟨x₂, hx₂, u₂, hj₂, rfl⟩
          exact Set.disjoint_left.mp (hdisj hj) hmem₁ (heq ▸ hmem₂)
      · ext x
        simp only [Set.iUnion_const, Set.mem_univ, iff_true]
        have hx : x ∈ ⋃ j, (castVec hM '' (R.T_tuple j : Set (Fin d → ℤ))) + (C_tilde j).carrier :=
          hunion ▸ Set.mem_univ x
        obtain ⟨_, ⟨j, rfl⟩, hx_j⟩ := hx
        dsimp only at hx_j
        rw [(hrep j).2] at hx_j
        obtain ⟨t, ht, c, hc, rfl⟩ := hx_j
        exact ⟨t, ht, c, hU_eq ▸ Set.mem_iUnion.mpr ⟨j, hc⟩, rfl⟩
      · rw [Set.mem_iUnion, Fin.exists_fin_one, hU_eq]
        exact h0mem
    have hU_eq_NZ := castVec_T_isDirectSum hM R U hU_tile
    rw [hU_eq] at hU_eq_NZ
    exact ⟨hC_disj, hU_eq_NZ, hper⟩
  · rintro ⟨hC_disj, hunion, hper⟩
    rw [mem_tileZero_iff_of_zero_mem h0T, mem_tile_iff]
    have hfd := castVec_T_fundamentalDomain hM R
    rw [isFundamentalDomain_def] at hfd
    have hds_T : ∀ j : Fin s,
        IsDirectSum (castVec hM '' (R.T : Set (Fin d → ℤ))) (C_tilde j).carrier
          ((castVec hM '' (R.T : Set (Fin d → ℤ))) + (C_tilde j).carrier) := by
      intro j
      rw [isDirectSum_add_iff]
      intro t₁ ht₁ c₁ hc₁ t₂ ht₂ c₂ hc₂ heq
      have hc₁' : c₁ ∈ (scaleSubgroup R.N (⊤ : AddSubgroup (ZVec d M')) : Set (ZVec d M')) :=
        hunion ▸ Set.mem_iUnion.mpr ⟨j, hc₁⟩
      have hc₂' : c₂ ∈ (scaleSubgroup R.N (⊤ : AddSubgroup (ZVec d M')) : Set (ZVec d M')) :=
        hunion ▸ Set.mem_iUnion.mpr ⟨j, hc₂⟩
      exact (isDirectSum_iff.mp hfd).2.1 t₁ ht₁ c₁ hc₁' t₂ ht₂ c₂ hc₂' heq
    have hrep : ∀ j : Fin s,
        IsDirectSum (castVec hM '' (R.T_tuple j : Set (Fin d → ℤ))) (C_tilde j).carrier
          ((castVec hM '' (R.T_tuple j : Set (Fin d → ℤ))) + (C_tilde j).carrier) ∧
        (castVec hM '' (R.T_tuple j : Set (Fin d → ℤ))) + (C_tilde j).carrier =
          (castVec hM '' (R.T : Set (Fin d → ℤ))) + (C_tilde j).carrier := by
      intro j
      have hrep_j := (castVec_directSum_T_tuple_eq hM R j).replace_of_periodic
        (castVec_directSum_T_ker hM R) (hper j)
      exact ⟨hrep_j.1.mpr (hds_T j), hrep_j.2⟩
    refine ⟨⟨fun j ↦ (hrep j).1, fun i j hij ↦ ?_, ?_⟩, ?_⟩
    · rw [Function.onFun, (hrep i).2, (hrep j).2, Set.disjoint_left]
      rintro _ ⟨t₁, ht₁, c₁, hc₁, rfl⟩ ⟨t₂, ht₂, c₂, hc₂, heq⟩
      have hc₁' : c₁ ∈ (scaleSubgroup R.N (⊤ : AddSubgroup (ZVec d M')) : Set (ZVec d M')) :=
        hunion ▸ Set.mem_iUnion.mpr ⟨i, hc₁⟩
      have hc₂' : c₂ ∈ (scaleSubgroup R.N (⊤ : AddSubgroup (ZVec d M')) : Set (ZVec d M')) :=
        hunion ▸ Set.mem_iUnion.mpr ⟨j, hc₂⟩
      have hceq := ((isDirectSum_iff.mp hfd).2.1 t₁ ht₁ c₁ hc₁' t₂ ht₂ c₂ hc₂' heq.symm).2
      exact Set.disjoint_left.mp (hC_disj hij) hc₁ (hceq ▸ hc₂)
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨t, ht, c, hc, htc⟩ := (isDirectSum_iff.mp hfd).2.2 x (Set.mem_univ x)
      rw [← hunion, Set.mem_iUnion] at hc
      obtain ⟨j, hj⟩ := hc
      refine ⟨j, ?_⟩
      rw [(hrep j).2]
      exact ⟨t, ht, c, hj, htc⟩
    · rw [hunion]
      exact (scaleSubgroup R.N ⊤).zero_mem

end InternalRigidTiles

end Papers.arxiv_2211_07140
