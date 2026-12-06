module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "p-adic Welch Bounds and
   p-adic Zauner Conjecture", arXiv:2209.06763, https://arxiv.org/abs/2209.06763, DOI:
   https://doi.org/10.1134/S207004662403004X. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.SpherePacking.ComplexEquiangular
public import PaperLib.LinearAlgebra.SymmetricPower.Pairing

import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Sym.Card

/-!
# Classical Complex Welch Bounds

Formalization of Section 1 (Welch Bounds) of K. Mahesh Krishna, *"p-adic Welch Bounds and p-adic
Zauner Conjecture"* (`arXiv:2209.06763v1`): arbitrary-order and first-order complex Welch bounds
for `n > d` unit vectors in `EuclideanSpace ℂ (Fin d)`, derived via lifting to normalized
symmetric-tuple vectors in `EuclideanSpace ℂ (Sym (Fin d) m)` and reducing to the first-order
complex Welch bound.

## Main declarations

- `Papers.arxiv_2209_06763.maxOffDiag`: off-diagonal maximum helper for `Fin n → Fin n → ℝ`.
- `Papers.arxiv_2209_06763.sum_norm_inner_pow_two_mul_ge`: higher-order sum Welch bound for
  `n > d` unit vectors in `ℂ^d`.
- `Papers.arxiv_2209_06763.sum_norm_inner_sq_ge`: first-order sum Welch bound (`m = 1`).
- `Papers.arxiv_2209_06763.maxOffDiag_norm_inner_pow_two_mul_ge`: higher-order max Welch bound.
- `Papers.arxiv_2209_06763.maxOffDiag_norm_inner_sq_ge`: first-order max Welch bound.
- `Papers.arxiv_2209_06763.welch_bounds`: combined classical Welch bounds theorem.

## Source correspondence

- `P-ADIC_WELCH.tex`:
  - Section 1, Theorem 1.1 (`P-ADIC_WELCH.tex:100-117`): `Papers.arxiv_2209_06763.welch_bounds`
    and its four component bounds (`sum_norm_inner_pow_two_mul_ge`, `sum_norm_inner_sq_ge`,
    `maxOffDiag_norm_inner_pow_two_mul_ge`, `maxOffDiag_norm_inner_sq_ge`).
-/

public section

namespace Papers.arxiv_2209_06763

section MaxOffDiag

/-- Maximum over off-diagonal index pairs `j ≠ k` in `Fin n`, returning `0` when `n ≤ 1`. -/
@[expose] noncomputable def maxOffDiag {n : ℕ} (f : Fin n → Fin n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).offDiag.Nonempty then
    ((Finset.univ : Finset (Fin n)).offDiag.image fun p ↦ f p.1 p.2).max' (h.image _)
  else 0

/-- Definitional unfolding of `maxOffDiag`. -/
theorem maxOffDiag_def {n : ℕ} (f : Fin n → Fin n → ℝ) :
    maxOffDiag f =
      if h : (Finset.univ : Finset (Fin n)).offDiag.Nonempty then
        ((Finset.univ : Finset (Fin n)).offDiag.image fun p ↦ f p.1 p.2).max' (h.image _)
      else 0 := rfl

private lemma offDiag_nonempty_of_one_lt {n : ℕ} (hn : 1 < n) :
    (Finset.univ : Finset (Fin n)).offDiag.Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_offDiag.mpr ?_⟩
  simp [Fin.ext_iff]

/-- Every off-diagonal entry is bounded above by `maxOffDiag f`. -/
theorem le_maxOffDiag {n : ℕ} (f : Fin n → Fin n → ℝ) {j k : Fin n} (hjk : j ≠ k) :
    f j k ≤ maxOffDiag f := by
  have hne : (Finset.univ : Finset (Fin n)).offDiag.Nonempty :=
    ⟨(j, k), Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ k, hjk⟩⟩
  rw [maxOffDiag_def]
  split_ifs
  exact Finset.le_max'
    ((Finset.univ : Finset (Fin n)).offDiag.image fun p ↦ f p.1 p.2) (f j k)
    (Finset.mem_image.mpr
      ⟨(j, k), Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ k, hjk⟩, rfl⟩)

/-- When `1 < n`, `maxOffDiag f` is attained at some off-diagonal pair `(j, k)` with `j ≠ k`. -/
theorem exists_ne_maxOffDiag_eq {n : ℕ} (hn : 1 < n) (f : Fin n → Fin n → ℝ) :
    ∃ j k : Fin n, j ≠ k ∧ f j k = maxOffDiag f := by
  have hne := offDiag_nonempty_of_one_lt hn
  obtain ⟨⟨j, k⟩, hjk, heq⟩ :=
    Finset.mem_image.mp (Finset.max'_mem _ (hne.image fun p : Fin n × Fin n ↦ f p.1 p.2))
  refine ⟨j, k, (Finset.mem_offDiag.mp hjk).2.2, ?_⟩
  rw [maxOffDiag_def]
  split_ifs
  exact heq

/-- The sum of off-diagonal entries is at most `n * (n - 1) * maxOffDiag f`. -/
theorem sum_offDiag_le_mul_maxOffDiag {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f p.1 p.2) ≤
      (n : ℝ) * ((n : ℝ) - 1) * maxOffDiag f := by
  have hle : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f p.1 p.2 ≤
      ∑ _p ∈ (Finset.univ : Finset (Fin n)).offDiag, maxOffDiag f :=
    Finset.sum_le_sum fun p hp ↦ le_maxOffDiag f (Finset.mem_offDiag.mp hp).2.2
  rw [Finset.sum_const, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    at hle
  have hcard : (((n * n - n : ℕ) : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hn_le : n ≤ n * n := Nat.le_mul_self n
    rw [Nat.cast_sub hn_le, Nat.cast_mul]; ring
  rwa [hcard] at hle

end MaxOffDiag

section WelchBounds

private lemma card_fiber_ofFn_sym {d m : ℕ} (s : Sym (Fin d) m) :
    ((Finset.univ : Finset (Fin m → Fin d)).filter fun f ↦ Sym.ofFn f = s).card =
      m.factorial / s.multiplicityFactorial := by
  classical
  obtain ⟨f₀, rfl⟩ := Sym.ofFn_surjective s
  have heq : (Finset.univ : Finset (Fin m → Fin d)).filter (fun f ↦ Sym.ofFn f = Sym.ofFn f₀) =
      Finset.image (fun σ : Equiv.Perm (Fin m) ↦ f₀ ∘ σ) Finset.univ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hf
      obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hf
      refine ⟨σ⁻¹, funext fun i ↦ ?_⟩
      simpa using (congrFun hσ (σ⁻¹ i)).symm
    · rintro ⟨σ, rfl⟩
      exact Sym.ofFn_comp_perm σ f₀
  rw [heq]
  let stab : Finset (Equiv.Perm (Fin m)) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ f₀ ∘ σ = f₀
  have hstab_card : stab.card = (Sym.ofFn f₀).multiplicityFactorial :=
    Sym.card_filter_stabilizer_ofFn f₀
  have hbij : Finset.card (Finset.univ : Finset (Equiv.Perm (Fin m))) =
      stab.card *
        (Finset.image (fun σ : Equiv.Perm (Fin m) ↦ f₀ ∘ σ) Finset.univ).card := by
    have huniv : Finset.univ =
        (Finset.image (fun σ : Equiv.Perm (Fin m) ↦ f₀ ∘ σ) Finset.univ).biUnion
          fun g ↦ Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ f₀ ∘ σ = g := by
      ext σ; simp
    have hdisj : ∀ g₁ ∈ Finset.image (fun σ : Equiv.Perm (Fin m) ↦ f₀ ∘ σ) Finset.univ,
        ∀ g₂ ∈ Finset.image (fun σ : Equiv.Perm (Fin m) ↦ f₀ ∘ σ) Finset.univ,
        g₁ ≠ g₂ → Disjoint
          (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ f₀ ∘ σ = g₁)
          (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ f₀ ∘ σ = g₂) := by
      intro g₁ _ g₂ _ hne
      rw [Finset.disjoint_left]
      intro σ h₁ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact hne (h₁.symm.trans h₂)
    have hfib : ∀ g ∈ Finset.image (fun σ : Equiv.Perm (Fin m) ↦ f₀ ∘ σ) Finset.univ,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦ f₀ ∘ σ = g).card = stab.card := by
      intro g hg
      obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp hg
      refine Finset.card_bij (fun σ _ ↦ σ * τ⁻¹) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab] at hσ ⊢
        funext i
        simpa [Equiv.Perm.mul_apply] using congrFun hσ (τ⁻¹ i)
      · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab] at hσ
        refine ⟨σ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        funext i
        simpa [Equiv.Perm.mul_apply] using congrFun hσ (τ i)
    conv_lhs => rw [huniv]
    rw [Finset.card_biUnion (fun g₁ hg₁ g₂ hg₂ hne ↦ hdisj g₁ hg₁ g₂ hg₂ hne),
      Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hstab_card] at hbij
  rw [hbij, Nat.mul_div_cancel_left _ (Sym.ofFn f₀).multiplicityFactorial_pos]

private lemma sum_pow_eq_sum_sym {d : ℕ} (m : ℕ) (g : Fin d → ℂ) :
    (∑ a : Fin d, g a) ^ m = ∑ s : Sym (Fin d) m,
      ((m.factorial / s.multiplicityFactorial : ℕ) : ℂ) * ((s : Multiset (Fin d)).map g).prod := by
  classical
  rw [Finset.sum_pow']
  change (∑ f : Fin m → Fin d, ∏ i : Fin m, g (f i)) = _
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin m → Fin d)) Sym.ofFn
    (fun f ↦ ∏ i : Fin m, g (f i))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hconst : ∀ f ∈ (Finset.univ : Finset (Fin m → Fin d)).filter (fun f ↦ Sym.ofFn f = s),
      (∏ i : Fin m, g (f i)) = ((s : Multiset (Fin d)).map g).prod := by
    intro f hf
    rw [Finset.mem_filter] at hf
    rw [← hf.2, Sym.coe_ofFn, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_fiber_ofFn_sym s]

private noncomputable def symLiftVec {d m : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (Fin (Nat.choose (d + m - 1) m)) :=
  let e : Sym (Fin d) m ≃ Fin (Nat.choose (d + m - 1) m) :=
    Fintype.equivFinOfCardEq (by rw [Sym.card_sym_eq_choose, Fintype.card_fin])
  WithLp.toLp 2 fun k ↦
    ((Real.sqrt ((m.factorial / (e.symm k).multiplicityFactorial : ℕ) : ℝ) : ℝ) : ℂ) *
      (((e.symm k : Multiset (Fin d)).map fun i ↦ v i).prod)

private lemma inner_symLiftVec {d m : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    inner ℂ (symLiftVec (m := m) u) (symLiftVec (m := m) v) = (inner ℂ u v) ^ m := by
  let e : Sym (Fin d) m ≃ Fin (Nat.choose (d + m - 1) m) :=
    Fintype.equivFinOfCardEq (by rw [Sym.card_sym_eq_choose, Fintype.card_fin])
  have hinner_uv : inner ℂ u v = ∑ a : Fin d, star (u a) * v a := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [RCLike.inner_apply, ← Complex.star_def, mul_comm]
  rw [hinner_uv, sum_pow_eq_sum_sym m fun a ↦ star (u a) * v a]
  rw [PiLp.inner_apply]
  refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    (e.symm.sum_comp fun s : Sym (Fin d) m ↦
      ((m.factorial / s.multiplicityFactorial : ℕ) : ℂ) *
        ((s : Multiset (Fin d)).map fun a ↦ star (u a) * v a).prod)
  rw [RCLike.inner_apply, mul_comm]
  change star (((Real.sqrt ((m.factorial / (e.symm k).multiplicityFactorial : ℕ) : ℝ) : ℝ) : ℂ) *
      (((e.symm k : Multiset (Fin d)).map fun i ↦ u i).prod)) *
    (((Real.sqrt ((m.factorial / (e.symm k).multiplicityFactorial : ℕ) : ℝ) : ℝ) : ℂ) *
      (((e.symm k : Multiset (Fin d)).map fun i ↦ v i).prod)) = _
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  have hsq : ((Real.sqrt ((m.factorial / (e.symm k).multiplicityFactorial : ℕ) : ℝ) : ℂ) *
      (Real.sqrt ((m.factorial / (e.symm k).multiplicityFactorial : ℕ) : ℝ) : ℂ)) =
      ((m.factorial / (e.symm k).multiplicityFactorial : ℕ) : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hprod : star (((e.symm k : Multiset (Fin d)).map fun i ↦ u i).prod) *
      (((e.symm k : Multiset (Fin d)).map fun i ↦ v i).prod) =
      (((e.symm k : Multiset (Fin d)).map fun a ↦ star (u a) * v a).prod) := by
    have hmap_star : star (((e.symm k : Multiset (Fin d)).map fun i ↦ u i).prod) =
        (((e.symm k : Multiset (Fin d)).map fun i ↦ star (u i)).prod) := by
      induction ((e.symm k : Multiset (Fin d))) using Multiset.induction with
      | empty => simp
      | cons a s ih => simp [ih, mul_comm]
    rw [hmap_star, ← Multiset.prod_map_mul]
  calc
    (star (((e.symm k : Multiset (Fin d)).map fun i ↦ u i).prod) *
        (Real.sqrt ((m.factorial / (e.symm k).multiplicityFactorial : ℕ) : ℝ) : ℂ)) *
      ((Real.sqrt ((m.factorial / (e.symm k).multiplicityFactorial : ℕ) : ℝ) : ℂ) *
        (((e.symm k : Multiset (Fin d)).map fun i ↦ v i).prod))
      = ((Real.sqrt ((m.factorial / (e.symm k).multiplicityFactorial : ℕ) : ℝ) : ℂ) *
          (Real.sqrt ((m.factorial / (e.symm k).multiplicityFactorial : ℕ) : ℝ) : ℂ)) *
        (star (((e.symm k : Multiset (Fin d)).map fun i ↦ u i).prod) *
          (((e.symm k : Multiset (Fin d)).map fun i ↦ v i).prod)) := by ring
    _ = _ := by rw [hsq, hprod]

private lemma norm_symLiftVec {d m : ℕ} {v : EuclideanSpace ℂ (Fin d)} (hv : ‖v‖ = 1) :
    ‖symLiftVec (m := m) v‖ = 1 := by
  have hsq : ‖symLiftVec (m := m) v‖ ^ 2 = 1 := by
    have hre : ((‖symLiftVec (m := m) v‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have hi := inner_symLiftVec (m := m) v v
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hv] at hi
      simpa using hi
    exact Complex.ofReal_inj.mp hre
  nlinarith [norm_nonneg (symLiftVec (m := m) v)]

private lemma pos_dim_and_two_le_of_unit {d n : ℕ} (hdn : d < n)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) : 0 < d ∧ 1 < n := by
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hdn
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst hd_eq
    have h0 := hτ ⟨0, hn_pos⟩
    have hzero : τ ⟨0, hn_pos⟩ = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero] at h0
    exact zero_ne_one h0
  exact ⟨hd_pos, by omega⟩

private lemma choose_pos_of_pos {d : ℕ} (hd : 0 < d) (m : ℕ) :
    0 < Nat.choose (d + m - 1) m :=
  Nat.choose_pos (by omega)

/-- **Higher-order complex Welch sum bound**: for `n > d` and unit vectors `τ₁, …, τₙ ∈ ℂ^d`,
`∑ j, ∑ k, ‖⟪τ j, τ k⟫_ℂ‖ ^ (2 * m) ≥ n ^ 2 / Nat.choose (d + m - 1) m` for every `m : ℕ`. -/
theorem sum_norm_inner_pow_two_mul_ge {n d : ℕ} (hdn : d < n)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) (m : ℕ) :
    (n : ℝ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) ≤
      ∑ j : Fin n, ∑ k : Fin n, ‖inner ℂ (τ j) (τ k)‖ ^ (2 * m) := by
  obtain ⟨hd_pos, _⟩ := pos_dim_and_two_le_of_unit hdn hτ
  have hw := Projectivization.welch_first_bound (n := Nat.choose (d + m - 1) m)
    (choose_pos_of_pos hd_pos m) (x := fun j ↦ symLiftVec (m := m) (τ j))
    (fun j ↦ norm_symLiftVec (hτ j))
  refine hw.trans_eq (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [inner_symLiftVec, norm_pow, ← pow_mul, mul_comm m 2]

/-- **First-order complex Welch sum bound**: for `n > d` and unit vectors `τ₁, …, τₙ ∈ ℂ^d`,
`∑ j, ∑ k, ‖⟪τ j, τ k⟫_ℂ‖ ^ 2 ≥ n ^ 2 / d`. -/
theorem sum_norm_inner_sq_ge {n d : ℕ} (hdn : d < n)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) :
    (n : ℝ) ^ 2 / (d : ℝ) ≤
      ∑ j : Fin n, ∑ k : Fin n, ‖inner ℂ (τ j) (τ k)‖ ^ 2 := by
  have h := sum_norm_inner_pow_two_mul_ge hdn hτ 1
  have hch : Nat.choose (d + 1 - 1) 1 = d := by simp
  simpa only [mul_one, hch] using h

/-- **Higher-order complex Welch max bound**: for `n > d` and unit vectors `τ₁, …, τₙ ∈ ℂ^d`,
`max_{j ≠ k} ‖⟪τ j, τ k⟫_ℂ‖ ^ (2 * m) ≥ (1 / (n - 1)) * (n / Nat.choose (d + m - 1) m - 1)` for
every `m : ℕ`. -/
theorem maxOffDiag_norm_inner_pow_two_mul_ge {n d : ℕ} (hdn : d < n)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) (m : ℕ) :
    (1 / ((n : ℝ) - 1)) * ((n : ℝ) / (Nat.choose (d + m - 1) m : ℝ) - 1) ≤
      maxOffDiag (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖ ^ (2 * m)) := by
  obtain ⟨_, hn_gt⟩ := pos_dim_and_two_le_of_unit hdn hτ
  have hsum := sum_norm_inner_pow_two_mul_ge hdn hτ m
  have hsplit : (∑ j : Fin n, ∑ k : Fin n, ‖inner ℂ (τ j) (τ k)‖ ^ (2 * m)) =
      (n : ℝ) + ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        ‖inner ℂ (τ p.1) (τ p.2)‖ ^ (2 * m) := by
    have hdiag : ∀ j : Fin n, ‖inner ℂ (τ j) (τ j)‖ ^ (2 * m) = 1 := fun j ↦ by
      rw [inner_self_eq_norm_sq_to_K, hτ j]
      norm_num
    rw [← Fintype.sum_prod_type', ← Finset.univ_product_univ,
      ← Finset.diag_union_offDiag (Finset.univ : Finset (Fin n)),
      Finset.sum_union (Finset.disjoint_diag_offDiag _)]
    congr 1
    rw [Finset.sum_diag, Finset.sum_congr rfl fun j _ ↦ hdiag j]
    simp
  have hoff := sum_offDiag_le_mul_maxOffDiag (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖ ^ (2 * m))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn_gt
    linarith
  have hcomb : (n : ℝ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) - (n : ℝ) ≤
      (n : ℝ) * ((n : ℝ) - 1) * maxOffDiag (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖ ^ (2 * m)) := by
    linarith
  have hdiv : ((n : ℝ) / (Nat.choose (d + m - 1) m : ℝ) - 1) ≤
      ((n : ℝ) - 1) * maxOffDiag (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖ ^ (2 * m)) := by
    nlinarith [show (n : ℝ) * ((n : ℝ) / (Nat.choose (d + m - 1) m : ℝ) - 1) =
        (n : ℝ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) - (n : ℝ) by field_simp [hn_pos.ne']]
  rw [mul_comm (1 / ((n : ℝ) - 1)), one_div, ← div_eq_mul_inv, div_le_iff₀ hn1_pos]
  linarith

/-- **First-order complex Welch max bound**: for `n > d` and unit vectors `τ₁, …, τₙ ∈ ℂ^d`,
`max_{j ≠ k} ‖⟪τ j, τ k⟫_ℂ‖ ^ 2 ≥ (n - d) / (d * (n - 1))`. -/
theorem maxOffDiag_norm_inner_sq_ge {n d : ℕ} (hdn : d < n)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) :
    ((n : ℝ) - (d : ℝ)) / ((d : ℝ) * ((n : ℝ) - 1)) ≤
      maxOffDiag (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖ ^ 2) := by
  obtain ⟨hd_pos, hn_gt⟩ := pos_dim_and_two_le_of_unit hdn hτ
  have h := maxOffDiag_norm_inner_pow_two_mul_ge hdn hτ 1
  have hch : Nat.choose (d + 1 - 1) 1 = d := by simp
  simp only [mul_one, hch] at h
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn_gt
    linarith
  refine h.trans_eq' ?_
  field_simp [hd_ne, hn1_ne]

/-- **Classical complex Welch bounds**: unified statement of the higher-order and first-order
sum and maximum-coherence Welch bounds for `n > d` unit vectors in `EuclideanSpace ℂ (Fin d)`. -/
theorem welch_bounds {n d : ℕ} (hdn : d < n)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) :
    (∀ m : ℕ, (n : ℝ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) ≤
        ∑ j : Fin n, ∑ k : Fin n, ‖inner ℂ (τ j) (τ k)‖ ^ (2 * m)) ∧
      ((n : ℝ) ^ 2 / (d : ℝ) ≤
        ∑ j : Fin n, ∑ k : Fin n, ‖inner ℂ (τ j) (τ k)‖ ^ 2) ∧
      (∀ m : ℕ, (1 / ((n : ℝ) - 1)) * ((n : ℝ) / (Nat.choose (d + m - 1) m : ℝ) - 1) ≤
        maxOffDiag (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖ ^ (2 * m))) ∧
      (((n : ℝ) - (d : ℝ)) / ((d : ℝ) * ((n : ℝ) - 1)) ≤
        maxOffDiag (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖ ^ 2)) :=
  ⟨sum_norm_inner_pow_two_mul_ge hdn hτ, sum_norm_inner_sq_ge hdn hτ,
    maxOffDiag_norm_inner_pow_two_mul_ge hdn hτ, maxOffDiag_norm_inner_sq_ge hdn hτ⟩

end WelchBounds

end Papers.arxiv_2209_06763
