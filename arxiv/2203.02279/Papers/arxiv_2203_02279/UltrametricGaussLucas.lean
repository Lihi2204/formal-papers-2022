module

public import Papers.arxiv_2203_02279.Radius
public import Papers.arxiv_2203_02279.VietaUltrametric

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# Non-Archimedean Gauss--Lucas Theorem over Ultrametric Fields

This module proves the non-Archimedean Gauss--Lucas theorem inside `Papers.arxiv_2203_02279`
over any characteristic-zero ultrametric normed field `K` for polynomials `P : K[X]` whose roots
and critical points split:

1. **Main theorem (`card_filter_roots_derivative_closedBall_ge`)**: if all roots of `P` lie in
   `Metric.closedBall a r`, then for every `1 ≤ k < P.natDegree`, the disk
   `Metric.closedBall a (nonarchimedeanGaussLucasRadius K P.natDegree r k)` contains at least `k`
   roots of `P.derivative` counted with multiplicity.
2. **First critical-point corollary (`exists_isRoot_derivative_closedBall`)**: when
   `2 ≤ P.natDegree`, `Metric.closedBall a (r * ‖(P.natDegree : K)‖ ^ (-(1 / (n - 1))))`
   contains at least one critical point of `P`.
3. **Global critical-point enclosure (`isRoot_derivative_mem_closedBall_mul_inv`)**: when
   `1 ≤ P.natDegree`, every critical point of `P` lies in
   `Metric.closedBall a (r * ‖(P.natDegree : K)‖⁻¹)`.
4. **Classical Gauss--Lucas recovery (`isRoot_derivative_mem_closedBall_of_norm_natCast_eq_one`)**:
   when `‖(n : K)‖ = 1` and `1 ≤ P.natDegree`, every critical point of `P` lies in
   `Metric.closedBall a r`.

## Main declarations

- `Papers.arxiv_2203_02279.card_filter_roots_derivative_closedBall_ge`
- `Papers.arxiv_2203_02279.exists_isRoot_derivative_closedBall`
- `Papers.arxiv_2203_02279.isRoot_derivative_mem_closedBall_mul_inv`
- `Papers.arxiv_2203_02279.isRoot_derivative_mem_closedBall_of_norm_natCast_eq_one`

## Source correspondence

Corresponds to Section 2 (, , , , lines 52--83)
and Section 3 (, , lines 87--148) of
`main.tex` (`arXiv:2203.02279`), formulated at the natural
generality of an arbitrary characteristic-zero ultrametric normed field.
-/

public section

namespace Papers.arxiv_2203_02279

open Polynomial

section Helpers

private lemma prod_lt_const_pow_of_nonempty {ι : Type*} {A : Finset ι} (hA : A.Nonempty)
    {f : ι → ℝ} {c : ℝ} (hc : 0 < c) (hf0 : ∀ a ∈ A, 0 ≤ f a) (hfc : ∀ a ∈ A, f a < c) :
    ∏ a ∈ A, f a < c ^ A.card := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA
  rw [← Finset.mul_prod_erase A f ha₀]
  have hcard : A.card = (A.erase a₀).card + 1 := (Finset.card_erase_add_one ha₀).symm
  rw [hcard, pow_succ']
  have hprod_le : ∏ a ∈ A.erase a₀, f a ≤ c ^ (A.erase a₀).card := by
    have hc_prod : c ^ (A.erase a₀).card = ∏ _a ∈ A.erase a₀, c := by
      rw [Finset.prod_const]
    rw [hc_prod]
    exact Finset.prod_le_prod₀ (fun a ha ↦ hf0 a (Finset.mem_of_mem_erase ha))
      (fun a ha ↦ (hfc a (Finset.mem_of_mem_erase ha)).le)
  have hprod_pos : 0 < c ^ (A.erase a₀).card := pow_pos hc _
  have hprod_nonneg : 0 ≤ ∏ a ∈ A.erase a₀, f a :=
    Finset.prod_nonneg fun a ha ↦ hf0 a (Finset.mem_of_mem_erase ha)
  calc f a₀ * ∏ a ∈ A.erase a₀, f a
      ≤ f a₀ * c ^ (A.erase a₀).card := mul_le_mul_of_nonneg_left hprod_le (hf0 a₀ ha₀)
    _ < c * c ^ (A.erase a₀).card :=
        mul_lt_mul_of_pos_right (hfc a₀ ha₀) hprod_pos

private lemma norm_esymm_ge_pow_of_lt_tail {K : Type*} [NormedField K] [IsUltrametricDist K]
    {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) {ω : Fin N → K}
    (hmono : Monotone fun i ↦ ‖ω i‖)
    (hlt_prev : ∀ j : Fin N, j.1 < m - 1 → ‖ω j‖ < ‖ω ⟨m - 1, by omega⟩‖)
    (hpos : 0 < ‖ω ⟨m - 1, by omega⟩‖) :
    ‖ω ⟨m - 1, by omega⟩‖ ^ (N - (m - 1)) ≤
      ‖(Finset.univ.val.map ω).esymm (N - (m - 1))‖ := by
  classical
  let d : ℕ := N - (m - 1)
  let idx : Fin N := ⟨m - 1, by omega⟩
  let I₀ : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ m - 1 ≤ i.1
  have hI₀_card : I₀.card = d := by
    have hcomp : (Finset.univ.filter fun i : Fin N ↦ i.1 < m - 1) = I₀ᶜ := by
      ext i
      simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      omega
    have hlt_card : (Finset.univ.filter fun i : Fin N ↦ i.1 < m - 1).card = m - 1 := by
      have himg : (Finset.univ.filter fun i : Fin N ↦ i.1 < m - 1) =
          (Finset.range (m - 1)).attach.image
            (fun t ↦ ⟨t.1, (Finset.mem_range.mp t.2).trans_le (by omega)⟩) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Fin.ext_iff, Subtype.exists, Finset.mem_range]
        exact ⟨fun hi ↦ ⟨i.1, hi, rfl⟩, fun ⟨t, ht, hti⟩ ↦ hti ▸ ht⟩
      rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hadd : I₀.card + I₀ᶜ.card = N := by
      simp
    rw [← hcomp, hlt_card] at hadd
    dsimp [d]
    omega
  have hI₀_mem : I₀ ∈ (Finset.univ : Finset (Fin N)).powersetCard d :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I₀, hI₀_card⟩
  have hesymm : (Finset.univ.val.map ω).esymm d =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d, ∏ i ∈ S, ω i := by
    rw [Finset.esymm_map_val]
  have hstrict : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d, S ≠ I₀ →
      ‖∏ i ∈ S, ω i‖ < ‖∏ i ∈ I₀, ω i‖ := by
    intro S hS hne
    have hS_card : S.card = d := (Finset.mem_powersetCard.mp hS).2
    let A : Finset (Fin N) := S \ I₀
    let B : Finset (Fin N) := I₀ \ S
    let C : Finset (Fin N) := S ∩ I₀
    have hcard_eq : A.card = B.card := by
      have h1 : A.card + C.card = d := by
        simp [A, C, hS_card]
      have h2 : B.card + C.card = d := by
        simpa [B, C, Finset.inter_comm, hI₀_card] using Finset.card_sdiff_add_card_inter I₀ S
      omega
    have hA_ne : A.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hne (Finset.eq_of_subset_of_card_le hempty (by omega))
    have hA_lt : ∏ a ∈ A, ‖ω a‖ < ‖ω idx‖ ^ A.card := by
      refine prod_lt_const_pow_of_nonempty hA_ne hpos (fun a _ ↦ norm_nonneg _) fun a ha ↦ ?_
      have ha_not : a ∉ I₀ := (Finset.mem_sdiff.mp ha).2
      simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha_not
      exact hlt_prev a ha_not
    have hB_ge : ‖ω idx‖ ^ B.card ≤ ∏ b ∈ B, ‖ω b‖ := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ hpos.le) fun b hb ↦ ?_
      have hb_mem : b ∈ I₀ := (Finset.mem_sdiff.mp hb).1
      simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and] at hb_mem
      exact hmono (by change idx.1 ≤ b.1; exact hb_mem)
    have hAB_lt : ∏ a ∈ A, ‖ω a‖ < ∏ b ∈ B, ‖ω b‖ := hA_lt.trans_le (hcard_eq ▸ hB_ge)
    have hC_pos : 0 < ∏ c ∈ C, ‖ω c‖ := by
      refine Finset.prod_pos fun c hc ↦ ?_
      have hc_mem : c ∈ I₀ := (Finset.mem_inter.mp hc).2
      simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and] at hc_mem
      exact hpos.trans_le (hmono (by change idx.1 ≤ c.1; exact hc_mem))
    have hdisj_S : Disjoint (S \ I₀) (S ∩ I₀) := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
      (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    have hdisj_I₀ : Disjoint (I₀ \ S) (I₀ ∩ S) := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
      (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    have hS_split : ‖∏ i ∈ S, ω i‖ = (∏ a ∈ A, ‖ω a‖) * ∏ c ∈ C, ‖ω c‖ := by
      rw [norm_prod]
      dsimp [A, C]
      rw [← Finset.prod_union hdisj_S, Finset.sdiff_union_inter]
    have hI₀_split : ‖∏ i ∈ I₀, ω i‖ = (∏ b ∈ B, ‖ω b‖) * ∏ c ∈ C, ‖ω c‖ := by
      rw [norm_prod]
      dsimp [B, C]
      rw [Finset.inter_comm S I₀, ← Finset.prod_union hdisj_I₀, Finset.sdiff_union_inter]
    rw [hS_split, hI₀_split]
    exact mul_lt_mul_of_pos_right hAB_lt hC_pos
  have hsum_eq : ‖(Finset.univ.val.map ω).esymm d‖ = ‖∏ i ∈ I₀, ω i‖ := by
    rw [hesymm]
    exact norm_sum_eq_of_lt hI₀_mem hstrict
  rw [hsum_eq, norm_prod]
  have hI₀_lb : ‖ω idx‖ ^ d ≤ ∏ i ∈ I₀, ‖ω i‖ := by
    rw [← hI₀_card, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ hpos.le) fun i hi ↦ ?_
    simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hmono (by change idx.1 ≤ i.1; exact hi)
  exact hI₀_lb

private lemma card_filter_roots_derivative_closedBall_zero_ge
    {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {P : K[X]} (hsplit : P.Splits) (hderiv : P.derivative.Splits)
    {r : ℝ} (hroots : ∀ z ∈ P.roots, z ∈ Metric.closedBall (0 : K) r)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < P.natDegree) :
    k ≤ (P.derivative.roots.filter
      (dist · (0 : K) ≤ nonarchimedeanGaussLucasRadius K P.natDegree r k)).card := by
  have hP1 : 1 ≤ P.natDegree := by omega
  have hr : 0 ≤ r := by
    have hcard : P.roots.card = P.natDegree := splits_iff_card_roots.mp hsplit
    have hne : P.roots ≠ 0 := Multiset.card_pos.mp (hcard ▸ hP1)
    obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hne
    have hzr := hroots z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hzr
    exact (norm_nonneg z).trans hzr
  have hdeg_deriv : P.derivative.natDegree = P.natDegree - 1 := natDegree_derivative P
  have hcard_deriv : P.derivative.roots.card = P.natDegree - 1 := by
    rw [splits_iff_card_roots.mp hderiv, hdeg_deriv]
  obtain ⟨ω, hmap, hmono⟩ := exists_norm_sorted_enum P.derivative.roots
  have hbound : ∀ m (hm1 : 1 ≤ m) (hmn : m < P.natDegree),
      ‖ω ⟨m - 1, by omega⟩‖ ≤ nonarchimedeanGaussLucasRadius K P.natDegree r m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm1 hmn
      by_contra! hgt
      have hR_nonneg : 0 ≤ nonarchimedeanGaussLucasRadius K P.natDegree r m :=
        nonarchimedeanGaussLucasRadius_nonneg K P.natDegree hr m
      have hpos : 0 < ‖ω ⟨m - 1, by omega⟩‖ := hR_nonneg.trans_lt hgt
      have hlt_prev : ∀ j : Fin P.derivative.roots.card, j.1 < m - 1 →
          ‖ω j‖ < ‖ω ⟨m - 1, by omega⟩‖ := by
        intro j hj
        have hm2 : 2 ≤ m := by omega
        have hj_le : j ≤ ⟨(m - 1) - 1, by omega⟩ := by
          change j.1 ≤ (m - 1) - 1
          omega
        have h1 : ‖ω j‖ ≤ ‖ω ⟨(m - 1) - 1, by omega⟩‖ := hmono hj_le
        have h2 : ‖ω ⟨(m - 1) - 1, by omega⟩‖ ≤
            nonarchimedeanGaussLucasRadius K P.natDegree r (m - 1) :=
          ih (m - 1) (by omega) (by omega) (by omega)
        have h3 : nonarchimedeanGaussLucasRadius K P.natDegree r (m - 1) ≤
            nonarchimedeanGaussLucasRadius K P.natDegree r m :=
          nonarchimedeanGaussLucasRadius_mono K r (by omega) (by omega) hmn
        exact (h1.trans (h2.trans h3)).trans_lt hgt
      have hlow : ‖ω ⟨m - 1, by omega⟩‖ ^ (P.natDegree - m) ≤
          ‖P.derivative.roots.esymm (P.natDegree - m)‖ := by
        have hge := norm_esymm_ge_pow_of_lt_tail (N := P.derivative.roots.card) (m := m) hm1
          (by omega) hmono hlt_prev hpos
        have hsub : P.derivative.roots.card - (m - 1) = P.natDegree - m := by omega
        rw [hmap, hsub] at hge
        exact hge
      have hup : ‖P.derivative.roots.esymm (P.natDegree - m)‖ ≤
          ‖(m : K) / (P.natDegree : K)‖ * r ^ (P.natDegree - m) :=
        norm_esymm_roots_derivative_le hP1 hsplit hderiv hroots hm1 hmn.le
      have hpow_le : ‖ω ⟨m - 1, by omega⟩‖ ^ (P.natDegree - m) ≤
          ‖(m : K) / (P.natDegree : K)‖ * r ^ (P.natDegree - m) := hlow.trans hup
      let d : ℕ := P.natDegree - m
      have hd_pos : 0 < d := by dsimp [d]; omega
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hrpow_le : (‖ω ⟨m - 1, by omega⟩‖ ^ d) ^ (1 / (d : ℝ)) ≤
          (‖(m : K) / (P.natDegree : K)‖ * r ^ d) ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) d) hpow_le (by positivity)
      have hlhs : (‖ω ⟨m - 1, by omega⟩‖ ^ d) ^ (1 / (d : ℝ)) = ‖ω ⟨m - 1, by omega⟩‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hd_ne,
          Real.rpow_one]
      have hrhs : (‖(m : K) / (P.natDegree : K)‖ * r ^ d) ^ (1 / (d : ℝ)) =
          r * ‖(m : K) / (P.natDegree : K)‖ ^ (1 / ((P.natDegree - m : ℕ) : ℝ)) := by
        rw [Real.mul_rpow (norm_nonneg _) (pow_nonneg hr d), ← Real.rpow_natCast r d,
          ← Real.rpow_mul hr, mul_one_div_cancel hd_ne, Real.rpow_one, mul_comm]
      have hrad : r * ‖(m : K) / (P.natDegree : K)‖ ^ (1 / ((P.natDegree - m : ℕ) : ℝ)) ≤
          nonarchimedeanGaussLucasRadius K P.natDegree r m :=
        le_nonarchimedeanGaussLucasRadius K r hm1 le_rfl hmn
      rw [hlhs, hrhs] at hrpow_le
      exact hgt.not_ge (hrpow_le.trans hrad)
  have hk_le_card : k ≤ P.derivative.roots.card := by omega
  exact (card_filter_closedBall_zero_ge_iff_norm_le hmap hmono hk1 hk_le_card
    (nonarchimedeanGaussLucasRadius K P.natDegree r k)).mpr (hbound k hk1 hkn)

end Helpers

section MainTheorems

/-- **Non-Archimedean Gauss--Lucas theorem** over any characteristic-zero ultrametric normed field:
if all roots of `P` lie in `Metric.closedBall a r`, then for every `1 ≤ k < P.natDegree`, the disk
`Metric.closedBall a (nonarchimedeanGaussLucasRadius K P.natDegree r k)` contains at least `k`
roots of `P.derivative` counted with multiplicity. -/
theorem card_filter_roots_derivative_closedBall_ge
    {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {P : K[X]} (hsplit : P.Splits) (hderiv : P.derivative.Splits)
    {a : K} {r : ℝ} (hroots : ∀ z ∈ P.roots, z ∈ Metric.closedBall a r)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < P.natDegree) :
    k ≤ (P.derivative.roots.filter
      (dist · a ≤ nonarchimedeanGaussLucasRadius K P.natDegree r k)).card := by
  let Q : K[X] := P.comp (X + C a)
  have hQ_deg : Q.natDegree = P.natDegree := by
    dsimp [Q]
    rw [← taylor_apply, natDegree_taylor]
  have hQ_split : Q.Splits := hsplit.comp_X_add_C a
  have hQ_deriv_eq : Q.derivative = P.derivative.comp (X + C a) := by
    dsimp [Q]
    rw [derivative_comp, derivative_X_add_C, one_mul]
  have hQ_deriv_split : Q.derivative.Splits := by
    rw [hQ_deriv_eq]
    exact hderiv.comp_X_add_C a
  have hQ_roots : ∀ z ∈ Q.roots, z ∈ Metric.closedBall (0 : K) r :=
    (forall_mem_roots_comp_X_add_C_iff P a r).mpr hroots
  have hQ_count := card_filter_roots_derivative_closedBall_zero_ge hQ_split hQ_deriv_split hQ_roots
    hk1 (hQ_deg.symm ▸ hkn)
  rw [hQ_deg, hQ_deriv_eq, card_filter_closedBall_roots_comp_X_add_C] at hQ_count
  exact hQ_count

/-- Over a characteristic-zero ultrametric normed field, if `P` has degree `n ≥ 2` and all roots of
`P` lie in `Metric.closedBall a r`, then
`Metric.closedBall a (r * ‖(P.natDegree : K)‖ ^ (-(1 / ((P.natDegree - 1 : ℕ) : ℝ))))` contains at
least one critical point of `P`. -/
theorem exists_isRoot_derivative_closedBall
    {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {P : K[X]} (hP : 2 ≤ P.natDegree) (hsplit : P.Splits) (hderiv : P.derivative.Splits)
    {a : K} {r : ℝ} (hroots : ∀ z ∈ P.roots, z ∈ Metric.closedBall a r) :
    ∃ ω : K, P.derivative.IsRoot ω ∧
      ω ∈ Metric.closedBall a (r * ‖(P.natDegree : K)‖ ^ (-(1 / ((P.natDegree - 1 : ℕ) : ℝ)))) := by
  have hcount := card_filter_roots_derivative_closedBall_ge hsplit hderiv hroots le_rfl (by omega)
  rw [nonarchimedeanGaussLucasRadius_one K hP r] at hcount
  have hne : P.derivative.roots.filter
      (dist · a ≤ r * ‖(P.natDegree : K)‖ ^ (-(1 / ((P.natDegree - 1 : ℕ) : ℝ)))) ≠ 0 :=
    Multiset.card_pos.mp (by omega)
  obtain ⟨ω, hω⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨hω_mem, hω_dist⟩ := Multiset.mem_filter.mp hω
  exact ⟨ω, isRoot_of_mem_roots hω_mem, Metric.mem_closedBall.mpr hω_dist⟩

/-- Over a characteristic-zero ultrametric normed field, if `P` has degree `n ≥ 1` and all roots of
`P` lie in `Metric.closedBall a r`, then every critical point of `P` lies in
`Metric.closedBall a (r * ‖(P.natDegree : K)‖⁻¹)`. -/
theorem isRoot_derivative_mem_closedBall_mul_inv
    {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {P : K[X]} (hP : 1 ≤ P.natDegree) (hsplit : P.Splits) (hderiv : P.derivative.Splits)
    {a : K} {r : ℝ} (hroots : ∀ z ∈ P.roots, z ∈ Metric.closedBall a r)
    {ω : K} (hω : P.derivative.IsRoot ω) :
    ω ∈ Metric.closedBall a (r * ‖(P.natDegree : K)‖⁻¹) := by
  have hderiv_ne : P.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hdeg_deriv : P.derivative.natDegree = P.natDegree - 1 := natDegree_derivative P
  rcases eq_or_lt_of_le hP with h1 | h2
  · have hroots_empty : P.derivative.roots = 0 := by
      rw [← Multiset.card_eq_zero, splits_iff_card_roots.mp hderiv, hdeg_deriv, ← h1]
    have hmem : ω ∈ P.derivative.roots := (mem_roots hderiv_ne).mpr hω
    rw [hroots_empty] at hmem
    simp at hmem
  · have hr : 0 ≤ r := by
      have hcard : P.roots.card = P.natDegree := splits_iff_card_roots.mp hsplit
      have hne : P.roots ≠ 0 := Multiset.card_pos.mp (hcard ▸ hP)
      obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hne
      have hzr := Metric.mem_closedBall.mp (hroots z hz)
      exact dist_nonneg.trans hzr
    let k : ℕ := P.natDegree - 1
    have hk1 : 1 ≤ k := by dsimp [k]; omega
    have hkn : k < P.natDegree := by dsimp [k]; omega
    have hcount := card_filter_roots_derivative_closedBall_ge hsplit hderiv hroots hk1 hkn
    have hcard_deriv : P.derivative.roots.card = k := by
      rw [splits_iff_card_roots.mp hderiv, hdeg_deriv]
    let rad := nonarchimedeanGaussLucasRadius K P.natDegree r k
    have hfilt_eq : P.derivative.roots.filter (dist · a ≤ rad) = P.derivative.roots :=
      Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) (hcard_deriv ▸ hcount)
    have hω_mem : ω ∈ P.derivative.roots.filter (dist · a ≤ rad) := by
      rw [hfilt_eq]
      exact (mem_roots hderiv_ne).mpr hω
    have hω_dist : dist ω a ≤ rad := (Multiset.mem_filter.mp hω_mem).2
    have hrad_le : rad ≤ r * ‖(P.natDegree : K)‖⁻¹ :=
      nonarchimedeanGaussLucasRadius_le_mul_inv K hr hk1 hkn
    exact Metric.mem_closedBall.mpr (hω_dist.trans hrad_le)

/-- When `‖(P.natDegree : K)‖ = 1` over a characteristic-zero ultrametric normed field (`n ≥ 1`),
every critical point of `P` lies in every closed disk containing all roots of `P`. -/
theorem isRoot_derivative_mem_closedBall_of_norm_natCast_eq_one
    {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {P : K[X]} (hP : 1 ≤ P.natDegree) (hsplit : P.Splits) (hderiv : P.derivative.Splits)
    (hn : ‖(P.natDegree : K)‖ = 1)
    {a : K} {r : ℝ} (hroots : ∀ z ∈ P.roots, z ∈ Metric.closedBall a r)
    {ω : K} (hω : P.derivative.IsRoot ω) :
    ω ∈ Metric.closedBall a r := by
  have hmem := isRoot_derivative_mem_closedBall_mul_inv hP hsplit hderiv hroots hω
  rwa [hn, inv_one, mul_one] at hmem

end MainTheorems

end Papers.arxiv_2203_02279
