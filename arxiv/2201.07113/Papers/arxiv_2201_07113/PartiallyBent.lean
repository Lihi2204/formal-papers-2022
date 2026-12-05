module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rumi Melih Pelen, "Three Weight Ternary
   Linear Codes from Non-Weakly Regular Bent Functions", arXiv:2201.07113 (v1),
   https://arxiv.org/abs/2201.07113. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.PAryGMMF
public import Papers.arxiv_2201_07113.CosetDecomp

/-!
# Balanced, $s$-Plateaued, and Partially Bent $p$-ary Functions

This module formalizes balancedness, Walsh supports, $s$-plateaued functions, directional
derivatives, partially bent functions, and disjoint-support plateaued bentness from Sections 2.2
and 3 (`main.tex:461-476, 581`) of Rumi Melih Pelen, *Three Weight Ternary Linear Codes from
Non-Weakly Regular Bent Functions* (`arXiv:2201.07113v1`):

- Balancedness (`IsBalancedOn`), Walsh support (`walshSupport`), and $s$-plateaued functions
  (`IsSPlateaued`).
- Directional derivatives (`directionalDeriv`), partially bent functions (`IsPartiallyBent`), and
  partial bentness of bent functions plus linear functionals (`isPartiallyBent_bent_add_linear`).
- Disjoint-support $s$-plateaued bent construction (`isPAryBent_of_sPlateaued_disjointSupport`).

## Main declarations

- `IsBalancedOn`: uniform fiber cardinality over $\mathrm{ZMod}\ p$.
- `walshSupport`, `IsSPlateaued`: Walsh support $\mathrm{Supp}(\hat{f})$ and $s$-plateaued
  $p$-ary functions.
- `directionalDeriv`, `IsPartiallyBent`, `isPartiallyBent_bent_add_linear`: directional derivatives
  $D_v f$ and partial bentness.
- `isPAryBent_of_sPlateaued_disjointSupport`: $p$-ary bentness from pairwise disjoint-support
  $s$-plateaued families.
- `isSPlateaued_bent_add_bilin`, `exists_isSPlateaued_disjointSupport_witness`: $s$-plateaued
  realizations for bent plus bilinear fiber maps and non-degenerate joint witness.

## Source correspondence

- Section 2 (`main.tex:461-476, 581`): `walshSupport` & `IsSPlateaued` (`main.tex:461-468`),
  `directionalDeriv` & `IsPartiallyBent` (`main.tex:468-473`), `isPartiallyBent_bent_add_linear`
  (`main.tex:472-473`), `isPAryBent_of_sPlateaued_disjointSupport`, `isSPlateaued_bent_add_bilin`
  (`main.tex:474-480`), and `IsBalancedOn` (`main.tex:581`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_07113

open Finset BooleanFunction
open scoped BigOperators

section PlateauedAndPartiallyBent

variable {p : ℕ} {V : Type*}

/-- A function `f : D → ZMod p` on a finite domain `D` is balanced over `ZMod p` if every fiber
`{x : D // f x = c}` (`c : ZMod p`) has the same cardinality. -/
def IsBalancedOn {D : Type*} [Fintype D] (f : D → ZMod p) : Prop :=
  ∀ c₁ c₂ : ZMod p, Fintype.card {x : D // f x = c₁} = Fintype.card {x : D // f x = c₂}

/-- Definitional unfolding of `IsBalancedOn`. -/
lemma isBalancedOn_def {D : Type*} [Fintype D] (f : D → ZMod p) :
    IsBalancedOn f =
      ∀ c₁ c₂ : ZMod p, Fintype.card {x : D // f x = c₁} = Fintype.card {x : D // f x = c₂} :=
  rfl

/-- Characterization of `IsBalancedOn`. -/
@[simp, grind =]
lemma isBalancedOn_iff {D : Type*} [Fintype D] {f : D → ZMod p} :
    IsBalancedOn f ↔
      ∀ c₁ c₂ : ZMod p, Fintype.card {x : D // f x = c₁} = Fintype.card {x : D // f x = c₂} :=
  Iff.rfl

/-- Support $\mathrm{Supp}(\hat{f}) := \{\alpha \in V \mid \hat{f}(\alpha) \ne 0\}$ of the $p$-ary
Walsh transform of $f$. -/
def walshSupport [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (B : LinearMap.BilinForm (ZMod p) V) (f : V → ZMod p) : Set V :=
  {α : V | paryWalshTransform B f α ≠ 0}

/-- Membership characterization for `walshSupport`. -/
@[simp, grind =]
lemma mem_walshSupport_iff [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} {α : V} :
    α ∈ walshSupport B f ↔ paryWalshTransform B f α ≠ 0 :=
  Iff.rfl

/-- A function $f : V \to \mathrm{ZMod}\ p$ is $s$-plateaued with respect to $B$ if for every
$\alpha \in V$, either $\|\hat{f}(\alpha)\| = p^{(\dim V + s)/2}$ or $\hat{f}(\alpha) = 0$. -/
def IsSPlateaued [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (B : LinearMap.BilinForm (ZMod p) V) (s : ℕ) (f : V → ZMod p) : Prop :=
  ∀ α : V,
    ‖paryWalshTransform B f α‖ =
      (p : ℝ) ^ (((Module.finrank (ZMod p) V + s : ℕ) : ℝ) / 2) ∨
      paryWalshTransform B f α = 0

/-- Directional derivative $D_v f(x) := f(x + v) - f(x)$ along $v \in V$. -/
def directionalDeriv [AddCommGroup V] (f : V → ZMod p) (v x : V) : ZMod p :=
  f (x + v) - f x

/-- Pointwise evaluation of `directionalDeriv`. -/
@[simp, grind =]
lemma directionalDeriv_apply [AddCommGroup V] (f : V → ZMod p) (v x : V) :
    directionalDeriv f v x = f (x + v) - f x :=
  rfl

/-- A function $f : V \to \mathrm{ZMod}\ p$ is partially bent if for every direction $v \in V$,
its derivative $D_v f$ is either balanced over $\mathrm{ZMod}\ p$ or constant on $V$. -/
def IsPartiallyBent [AddCommGroup V] [Fintype V] (f : V → ZMod p) : Prop :=
  ∀ v : V, IsBalancedOn (directionalDeriv f v) ∨ ∃ c : ZMod p, ∀ x : V, directionalDeriv f v x = c

/-- Every bent function plus a linear functional $x \mapsto g(x) + \ell(x)$ is partially bent
whenever $B$ is nondegenerate and $g$ is bent. -/
theorem isPartiallyBent_bent_add_linear [Fact p.Prime] [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] [Fintype V] {B : LinearMap.BilinForm (ZMod p) V}
    (hB_nd : B.Nondegenerate) {g : V → ZMod p} (hg : IsPAryBent B g) (ℓ : V →ₗ[ZMod p] ZMod p) :
    IsPartiallyBent (fun x ↦ g x + ℓ x) := by
  have hp : p.Prime := Fact.out
  intro v
  by_cases hv : v = 0
  · right
    refine ⟨0, fun x ↦ ?_⟩
    simp [directionalDeriv, hv]
  · left
    intro c₁ c₂
    have hsum_zero :
        ∑ x : V, pRootOfUnityZMod p (directionalDeriv (fun y ↦ g y + ℓ y) v x) = 0 := by
      classical
      have hlin : ∀ x : V, directionalDeriv (fun y ↦ g y + ℓ y) v x = (g (x + v) - g x) + ℓ v := by
        intro x
        simp only [directionalDeriv_apply, map_add]
        ring
      simp_rw [hlin, pRootOfUnityZMod_add, ← Finset.sum_mul]
      suffices h0 : (∑ x : V, pRootOfUnityZMod p (g (x + v) - g x)) = 0 by rw [h0, zero_mul]
      have hexp :
          (Fintype.card V : ℂ) * ∑ x : V, pRootOfUnityZMod p (g (x + v) - g x) =
            ∑ α : V, (‖paryWalshTransform B g α‖ : ℂ) ^ 2 * pRootOfUnityZMod p (B α v) := by
        have hnorm_sq (α : V) :
            (‖paryWalshTransform B g α‖ : ℂ) ^ 2 =
              paryWalshTransform B g α * star (paryWalshTransform B g α) := by
          rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.star_def,
            ← Complex.mul_conj]
        have hexpand (α : V) :
            (‖paryWalshTransform B g α‖ : ℂ) ^ 2 * pRootOfUnityZMod p (B α v) =
              ∑ x : V, ∑ y : V,
                pRootOfUnityZMod p (g y - B α y) * star (pRootOfUnityZMod p (g x - B α x)) *
                  pRootOfUnityZMod p (B α v) := by
          rw [hnorm_sq, paryWalshTransform_def, star_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
        simp_rw [hexpand]
        rw [Finset.sum_comm]
        have hswap :
            (∑ x : V, ∑ α : V, ∑ y : V,
              pRootOfUnityZMod p (g y - B α y) * star (pRootOfUnityZMod p (g x - B α x)) *
                pRootOfUnityZMod p (B α v)) =
              ∑ x : V, ∑ y : V,
                pRootOfUnityZMod p (g y - g x) *
                  ∑ α : V, pRootOfUnityZMod p (B α (x + v - y)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [star_pRootOfUnityZMod_eq_neg, ← pRootOfUnityZMod_add, ← pRootOfUnityZMod_add,
            ← pRootOfUnityZMod_add]
          congr 1
          simp only [map_add, map_sub]
          ring
        rw [hswap, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have horth (y : V) :
            (∑ α : V, pRootOfUnityZMod p (B α (x + v - y))) =
              if y = x + v then (Fintype.card V : ℂ) else 0 := by
          by_cases hy : y = x + v
          · subst hy
            simp
          · simp only [hy, ↓reduceIte]
            let φ : V →ₗ[ZMod p] ZMod p :=
              { toFun := fun α ↦ B α (x + v - y)
                map_add' := fun a b ↦ B.add_left a b _
                map_smul' := fun r a ↦ by simp }
            have hφ : φ ≠ 0 := by
              intro h0
              have hw_ne : x + v - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
              apply hw_ne
              refine hB_nd.2 (x + v - y) fun α ↦ ?_
              have : φ α = 0 := by rw [h0]; rfl
              exact this
            exact sum_pRootOfUnityZMod_linearMap_of_ne_zero hφ
        simp_rw [horth]
        rw [Finset.sum_eq_single (x + v) (fun _ _ hne ↦ by simp [hne])
          (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
        simp [mul_comm]
      have hamp : ∀ α : V, (‖paryWalshTransform B g α‖ : ℂ) ^ 2 = (Fintype.card V : ℂ) := by
        intro α
        rw [hg α, card_eq_pow_finrank (p := p)]
        have hr : ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) ^ 2 =
            ((p ^ Module.finrank (ZMod p) V : ℕ) : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg p), Nat.cast_two,
            div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_natCast]
          norm_cast
        exact_mod_cast hr
      simp_rw [hamp, ← Finset.mul_sum] at hexp
      have hα_sum : (∑ α : V, pRootOfUnityZMod p (B α v)) = 0 := by
        let φ : V →ₗ[ZMod p] ZMod p :=
          { toFun := fun α ↦ B α v
            map_add' := fun a b ↦ B.add_left a b v
            map_smul' := fun r a ↦ by simp }
        have hφ : φ ≠ 0 := by
          intro h0
          exact hv (hB_nd.2 v fun α ↦ by change φ α = 0; rw [h0]; rfl)
        exact sum_pRootOfUnityZMod_linearMap_of_ne_zero hφ
      rw [hα_sum, mul_zero] at hexp
      exact (mul_eq_zero.mp hexp).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    let cnt : ZMod p → ℤ := fun c ↦ ((Finset.univ.filter fun x : V ↦
      directionalDeriv (fun y ↦ g y + ℓ y) v x = c).card : ℤ)
    classical
    have hfib : (∑ c : ZMod p, (cnt c : ℂ) * pRootOfUnityZMod p c) = 0 := by
      rw [← hsum_zero]
      have hunion : (Finset.univ : Finset V) =
          Finset.univ.biUnion (fun c : ZMod p ↦
            Finset.univ.filter fun x : V ↦ directionalDeriv (fun y ↦ g y + ℓ y) v x = c) := by
        ext x; simp
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod p))
          (fun c : ZMod p ↦
            Finset.univ.filter fun x : V ↦ directionalDeriv (fun y ↦ g y + ℓ y) v x = c) := by
        intro a _ b _ hab
        exact Finset.disjoint_filter.mpr fun _ _ ha hb ↦ hab (ha.symm.trans hb)
      conv_rhs => rw [hunion, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hterm : ∀ x ∈ Finset.univ.filter
          (fun x : V ↦ directionalDeriv (fun y ↦ g y + ℓ y) v x = c),
          pRootOfUnityZMod p (directionalDeriv (fun y ↦ g y + ℓ y) v x) =
            pRootOfUnityZMod p c := fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      simp [cnt]
    have hconst := eq_const_of_sum_int_mul_pRootOfUnityZMod_eq_zero cnt hfib
    have hcard_eq (c : ZMod p) :
        (Fintype.card {x : V // directionalDeriv (fun y ↦ g y + ℓ y) v x = c} : ℤ) = cnt c := by
      rw [Fintype.card_subtype]
    exact Int.ofNat.inj ((hcard_eq c₁).trans ((hconst c₁).trans
      ((hconst c₂).symm.trans (hcard_eq c₂).symm)))

/-- Disjoint-support $s$-plateaued GMMF bentness: if each $f_y : V_1 \to \mathrm{ZMod}\ p$
($y \in V_2$, $\dim V_2 = s$) is $s$-plateaued on a nondegenerate $(V_1, B_1)$ with pairwise
disjoint Walsh supports across distinct $y \in V_2$, then $(x, y) \mapsto f_y(x)$ is $p$-ary bent
on $(V_1 \times V_2, B_1 \times B_2)$. -/
theorem isPAryBent_of_sPlateaued_disjointSupport [Fact p.Prime]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod p) V₁] [FiniteDimensional (ZMod p) V₁]
    [Fintype V₁] [AddCommGroup V₂] [Module (ZMod p) V₂] [FiniteDimensional (ZMod p) V₂]
    [Fintype V₂] {B₁ : LinearMap.BilinForm (ZMod p) V₁} (hB₁_nd : B₁.Nondegenerate)
    (B₂ : LinearMap.BilinForm (ZMod p) V₂) {fFam : V₂ → V₁ → ZMod p}
    (hplat : ∀ y : V₂, IsSPlateaued B₁ (Module.finrank (ZMod p) V₂) (fFam y))
    (hdisj : Pairwise fun y₁ y₂ ↦ Disjoint (walshSupport B₁ (fFam y₁))
      (walshSupport B₁ (fFam y₂))) :
    IsPAryBent (B₁.prod B₂) (fun xy : V₁ × V₂ ↦ fFam xy.2 xy.1) := by
  classical
  have hp : p.Prime := Fact.out
  let m := Module.finrank (ZMod p) V₁
  let s := Module.finrank (ZMod p) V₂
  have hsupp_card (y : V₂) :
      (walshSupport B₁ (fFam y)).toFinset.card * p ^ s = p ^ m := by
    have hpar := sum_normSq_paryWalshTransform hB₁_nd (fFam y)
    have hterm (α : V₁) :
        ‖paryWalshTransform B₁ (fFam y) α‖ ^ 2 =
          if α ∈ (walshSupport B₁ (fFam y)).toFinset then ((p ^ (m + s) : ℕ) : ℝ) else 0 := by
      by_cases hα : α ∈ (walshSupport B₁ (fFam y)).toFinset
      · simp only [hα, ↓reduceIte]
        have hne : paryWalshTransform B₁ (fFam y) α ≠ 0 := Set.mem_toFinset.mp hα
        have hamp := (hplat y α).resolve_right hne
        rw [hamp, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg p), Nat.cast_two,
          div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_natCast]
        norm_cast
      · simp only [hα, ↓reduceIte]
        have hz : paryWalshTransform B₁ (fFam y) α = 0 := by
          by_contra hne
          exact hα (Set.mem_toFinset.mpr hne)
        simp [hz]
    simp_rw [hterm] at hpar
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, card_eq_pow_finrank (p := p)] at hpar
    have hnat : (walshSupport B₁ (fFam y)).toFinset.card * p ^ (m + s) = p ^ (2 * m) := by
      have hcast :
          (((walshSupport B₁ (fFam y)).toFinset.card * p ^ (m + s) : ℕ) : ℝ) =
            ((p ^ (2 * m) : ℕ) : ℝ) := by
        push_cast at hpar ⊢
        calc ((walshSupport B₁ (fFam y)).toFinset.card : ℝ) * (p : ℝ) ^ (m + s)
          _ = (((p : ℝ) ^ m) ^ 2 : ℝ) := hpar
          _ = (p : ℝ) ^ (2 * m) := by rw [← pow_mul, mul_comm]
      exact Nat.cast_injective hcast
    have hmul : ((walshSupport B₁ (fFam y)).toFinset.card * p ^ s) * p ^ m = p ^ m * p ^ m := by
      calc ((walshSupport B₁ (fFam y)).toFinset.card * p ^ s) * p ^ m
        _ = (walshSupport B₁ (fFam y)).toFinset.card * (p ^ m * p ^ s) := by ring
        _ = (walshSupport B₁ (fFam y)).toFinset.card * p ^ (m + s) := by rw [← pow_add]
        _ = p ^ (2 * m) := hnat
        _ = p ^ m * p ^ m := by rw [two_mul, pow_add]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos m) hmul
  have hunion_univ :
      Finset.univ.biUnion (fun y : V₂ ↦ (walshSupport B₁ (fFam y)).toFinset) = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hpdisj : Set.PairwiseDisjoint (Finset.univ : Finset V₂)
        (fun y : V₂ ↦ (walshSupport B₁ (fFam y)).toFinset) :=
      fun y₁ _ y₂ _ hy ↦ Set.disjoint_toFinset.mpr (hdisj hy)
    rw [Finset.card_biUnion hpdisj]
    have hsum :
        (∑ y : V₂, (walshSupport B₁ (fFam y)).toFinset.card) * p ^ s =
          Fintype.card V₁ * p ^ s := by
      rw [Finset.sum_mul]
      have hc2 : Fintype.card V₂ = p ^ s := card_eq_pow_finrank (p := p)
      have hc1 : Fintype.card V₁ = p ^ m := card_eq_pow_finrank (p := p)
      simp_rw [hsupp_card]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hc2, hc1, mul_comm]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos s) hsum
  have hbent_swap : IsPAryBent (B₂.prod B₁) (fun yx : V₂ × V₁ ↦ fFam yx.1 yx.2) := by
    refine isPAryBent_of_plateaued_disjointSupport (B₁ := B₂) (B₂ := B₁) ?_ ?_
    · intro α₁
      have hmem : α₁ ∈ Finset.univ.biUnion (fun y : V₂ ↦ (walshSupport B₁ (fFam y)).toFinset) := by
        rw [hunion_univ]; exact Finset.mem_univ α₁
      obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.mp hmem
      refine ⟨y, Set.mem_toFinset.mp hy, fun y' hy' ↦ ?_⟩
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) hy' (Set.mem_toFinset.mp hy)
    · intro y α₁ hne
      have hamp := (hplat y α₁).resolve_right hne
      rwa [Nat.add_comm] at hamp
  rintro ⟨α₁, α₂⟩
  have hswap_walsh :
      paryWalshTransform (B₁.prod B₂) (fun xy : V₁ × V₂ ↦ fFam xy.2 xy.1) (α₁, α₂) =
        paryWalshTransform (B₂.prod B₁) (fun yx : V₂ × V₁ ↦ fFam yx.1 yx.2) (α₂, α₁) := by
    rw [paryWalshTransform_def, paryWalshTransform_def]
    refine Finset.sum_bij (fun xy _ ↦ (xy.2, xy.1)) (fun _ _ ↦ Finset.mem_univ _)
      (fun a b _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun yx _ ↦ ⟨(yx.2, yx.1), Finset.mem_univ _, by ext <;> rfl⟩)
      (fun xy _ ↦ ?_)
    simp [LinearMap.BilinForm.prod_apply, add_comm]
  rw [hswap_walsh, hbent_swap (α₂, α₁), Module.finrank_prod, Module.finrank_prod, Nat.add_comm]

/-- For any $p$-ary bent function $g : V_1 \to \mathrm{ZMod}\ p$ on $(V_1, B_1)$ and nondegenerate
bilinear form $B_2$ on $V_2$ of dimension $s = \dim V_2$, each fiber map
$(x, y) \mapsto g(x) + B_2(z, y)$ is $s$-plateaued on $(V_1 \times V_2, B_1 \times B_2)$ with
Walsh support $V_1 \times \{z\}$. -/
theorem isSPlateaued_bent_add_bilin [Fact p.Prime] {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [FiniteDimensional (ZMod p) V₁] [Fintype V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂] [FiniteDimensional (ZMod p) V₂] [Fintype V₂]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {B₂ : LinearMap.BilinForm (ZMod p) V₂}
    (hB₂_nd : B₂.Nondegenerate) {g : V₁ → ZMod p} (hg : IsPAryBent B₁ g) (z : V₂) :
    let fz : V₁ × V₂ → ZMod p := fun xy ↦ g xy.1 + B₂ z xy.2
    IsSPlateaued (B₁.prod B₂) (Module.finrank (ZMod p) V₂) fz ∧
      walshSupport (B₁.prod B₂) fz = {α : V₁ × V₂ | α.2 = z} := by
  classical
  have hp : p.Prime := Fact.out
  have hsep (α₁ : V₁) (α₂ : V₂) :
      paryWalshTransform (B₁.prod B₂) (fun xy ↦ g xy.1 + B₂ z xy.2) (α₁, α₂) =
        paryWalshTransform B₁ g α₁ * ∑ y : V₂, pRootOfUnityZMod p (B₂ z y - B₂ α₂ y) := by
    rw [paryWalshTransform_def, Fintype.sum_prod_type, paryWalshTransform_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← pRootOfUnityZMod_add]
    congr 1
    simp only [LinearMap.BilinForm.prod_apply]
    ring
  have hwalsh_eq (α₁ : V₁) :
      paryWalshTransform (B₁.prod B₂) (fun xy ↦ g xy.1 + B₂ z xy.2) (α₁, z) =
        Complex.ofReal ((p : ℝ) ^ (Module.finrank (ZMod p) V₂)) *
          paryWalshTransform B₁ g α₁ := by
    rw [hsep, sum_pRootOfUnityZMod_bilin hB₂_nd, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      card_eq_pow_finrank (p := p), mul_comm, Complex.ofReal_pow, Complex.ofReal_natCast,
      Nat.cast_pow]
  have hwalsh_ne (α₁ : V₁) {α₂ : V₂} (hα : α₂ ≠ z) :
      paryWalshTransform (B₁.prod B₂) (fun xy ↦ g xy.1 + B₂ z xy.2) (α₁, α₂) = 0 := by
    rw [hsep, sum_pRootOfUnityZMod_bilin hB₂_nd, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hα),
      mul_zero]
  refine ⟨fun ⟨α₁, α₂⟩ ↦ ?_, Set.ext fun ⟨α₁, α₂⟩ ↦ ?_⟩
  · by_cases hα : α₂ = z
    · left
      subst hα
      rw [hwalsh_eq α₁, norm_mul,
        Complex.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg p) _), hg α₁, Module.finrank_prod]
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
      rw [← Real.rpow_natCast (p : ℝ) (Module.finrank (ZMod p) V₂), ← Real.rpow_add hp_pos]
      congr 1
      push_cast
      ring
    · right
      exact hwalsh_ne α₁ hα
  · simp only [mem_walshSupport_iff, Set.mem_ofPred_eq]
    by_cases hα : α₂ = z
    · subst hα
      rw [hwalsh_eq α₁]
      simp only [iff_true, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero,
        pow_eq_zero_iff', Nat.cast_eq_zero, hp.ne_zero, false_and, false_or]
      intro h0
      have hn := hg α₁
      rw [h0, norm_zero] at hn
      exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _).ne hn
    · rw [hwalsh_ne α₁ hα]
      simp [hα]

/-- Concrete non-degenerate joint witness for `IsSPlateaued` and
`isPAryBent_of_sPlateaued_disjointSupport` on $(\mathbb{F}_3^2 \times \mathbb{F}_3^1)$. -/
theorem exists_isSPlateaued_disjointSupport_witness :
    let V₁ := Fin 2 → ZMod 3
    let V₂ := Fin 1 → ZMod 3
    let B₁ : LinearMap.BilinForm (ZMod 3) V₁ := dotProductBilin (ZMod 3) (ZMod 3)
    let B₂ : LinearMap.BilinForm (ZMod 3) V₂ := dotProductBilin (ZMod 3) (ZMod 3)
    ∃ fFam : V₂ → (V₁ × V₂) → ZMod 3,
      (∀ y : V₂, IsSPlateaued (B₁.prod B₂) (Module.finrank (ZMod 3) V₂) (fFam y)) ∧
      (Pairwise fun y₁ y₂ ↦
        Disjoint (walshSupport (B₁.prod B₂) (fFam y₁)) (walshSupport (B₁.prod B₂) (fFam y₂))) ∧
      IsPAryBent ((B₁.prod B₂).prod B₂) (fun xy : (V₁ × V₂) × V₂ ↦ fFam xy.2 xy.1) := by
  let V₁ := Fin 2 → ZMod 3
  let V₂ := Fin 1 → ZMod 3
  let B₁ : LinearMap.BilinForm (ZMod 3) V₁ := dotProductBilin (ZMod 3) (ZMod 3)
  let B₂ : LinearMap.BilinForm (ZMod 3) V₂ := dotProductBilin (ZMod 3) (ZMod 3)
  have hB₁_nd : B₁.Nondegenerate := nondegenerate_dotProductBilin 3 (Fin 2)
  have hB₂_nd : B₂.Nondegenerate := nondegenerate_dotProductBilin 3 (Fin 1)
  have hg : IsPAryBent B₁ (quadForm (![1, 1] : Fin 2 → ZMod 3)) :=
    isPAryBent_quadForm (p := 3) (by decide) (by decide)
  let fFam : V₂ → (V₁ × V₂) → ZMod 3 :=
    fun z xy ↦ quadForm (![1, 1] : Fin 2 → ZMod 3) xy.1 + B₂ z xy.2
  have hplat : ∀ z : V₂, IsSPlateaued (B₁.prod B₂) (Module.finrank (ZMod 3) V₂) (fFam z) :=
    fun z ↦ (isSPlateaued_bent_add_bilin hB₂_nd hg z).1
  have hdisj : Pairwise fun z₁ z₂ ↦
      Disjoint (walshSupport (B₁.prod B₂) (fFam z₁)) (walshSupport (B₁.prod B₂) (fFam z₂)) := by
    intro z₁ z₂ hne
    rw [(isSPlateaued_bent_add_bilin hB₂_nd hg z₁).2,
      (isSPlateaued_bent_add_bilin hB₂_nd hg z₂).2, Set.disjoint_left]
    intro α h₁ h₂
    exact hne (h₁.symm.trans h₂)
  exact ⟨fFam, hplat, hdisj,
    isPAryBent_of_sPlateaued_disjointSupport (LinearMap.BilinForm.nondegenerate_prod_iff.mpr
      ⟨hB₁_nd, hB₂_nd⟩) B₂ hplat hdisj⟩

end PlateauedAndPartiallyBent

end Papers.arxiv_2201_07113
