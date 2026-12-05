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

public import Papers.arxiv_2201_07113.PartiallyBent

/-!
# Generalized Maiorana–McFarland (GMMF) Bent Constructions

This module formalizes the Generalized Maiorana–McFarland (GMMF) bent constructions in Section 2.2
(`\label{matback}`, `main.tex:477-519`) of Rumi Melih Pelen, *Three Weight Ternary Linear Codes
from Non-Weakly Regular Bent Functions* (`arXiv:2201.07113v1`):

- The GMMF construction $F(x, y, z) = f^{(z)}(x) + B_2(z, y)$ (`pelenGMMF`), its Walsh transform,
  bentness, KSW sign, and dual $F^*(x, y, z) = (f^{(y)})^*(x) - B_2(y, z)$.
- Weak regularity and non-weak regularity criteria, index sets $W^+(F)$ and $W^-(F)$, sign-set
  product formulas $B_\pm(F) = V_1 \times W^\pm(F) \times V_2$, dual-bentness criteria, dual
  Walsh transform, dual sign sets $B_\pm(F^*)$, and non-degenerate subspace structure of
  $B_\pm(F)$.

## Main declarations

- `pelenGMMF`, `paryWalshTransform_pelenGMMF`, `pelenGMMF_bent_and_dual`: GMMF function, Walsh
  transform, bentness, and KSW dual.
- `pelenGMMF_weaklyRegular_iff`, `pelenGMMF_nonWeaklyRegular_iff`: weak and non-weak regularity
  characterizations.
- `gmmfPosIndexSet`, `gmmfNegIndexSet`, `pelenGMMF_posSet_eq`, `pelenGMMF_negSet_eq`: index sets
  $W^\pm(F)$ and product structure of $B_\pm(F)$.
- `pelenGMMF_dualBent_iff`, `pelenGMMF_dualBent_of_weaklyRegular`,
  `paryWalshTransform_pelenGMMF_dual`, `pelenGMMF_dual_posSet_negSet`: dual-bentness, dual Walsh
  transform, and dual sign sets $B_\pm(F^*)$.
- `pelenGMMF_posSet_submodule`, `pelenGMMF_negSet_submodule`: non-degenerate subspace realization
  of $B_\pm(F)$.

## Source correspondence

- Section 2.2 (`main.tex:477-519`): `pelenGMMF` (`\eqref{gmmf}`),
  `paryWalshTransform_pelenGMMF` (`\eqref{typ}`, `\eqref{typp}`), `pelenGMMF_bent_and_dual`
  (`\eqref{gmmfdual}`), `pelenGMMF_weaklyRegular_iff` & `pelenGMMF_nonWeaklyRegular_iff`
  (Observation `\ref{nwrb}`), `pelenGMMF_posSet_eq` & `pelenGMMF_negSet_eq` (`\eqref{cos}`),
  `pelenGMMF_dualBent_iff` & `pelenGMMF_dualBent_of_weaklyRegular` (Remark `\ref{rem1}`),
  `paryWalshTransform_pelenGMMF_dual` (`\eqref{typpp}`), and `pelenGMMF_dual_posSet_negSet`
  (`\eqref{coss}`–`\eqref{cosss}`).

## Formalization notes

None (in the intermediate display `\eqref{typpp}` at `main.tex:511`, $\xi_\beta^{-1}$ is a
typographical slip for $\xi_{-\gamma}^{-1}$ matching `main.tex:508`, and `\eqref{coss}`–
`\eqref{cosss}` pair $-W^+(F)$ and $-W^-(F)$ across $B_+(F^*)$ and $B_-(F^*)$ according to
$p^m \bmod 4$; both exact identities are proved in `paryWalshTransform_pelenGMMF_dual` and
`pelenGMMF_dual_posSet_negSet`).
-/

@[expose] public section

namespace Papers.arxiv_2201_07113

open Finset BooleanFunction
open scoped BigOperators

section PelenGMMFDefs

variable {p : ℕ} {V₁ V₂ : Type*}

/-- The Generalized Maiorana–McFarland (GMMF) function
$F(x, y, z) = f^{(z)}(x) + B_2(z, y)$ on $V_1 \times V_2 \times V_2$. -/
def pelenGMMF [AddCommGroup V₂] [Module (ZMod p) V₂]
    (B₂ : LinearMap.BilinForm (ZMod p) V₂) (fFam : V₂ → V₁ → ZMod p)
    (xyz : V₁ × V₂ × V₂) : ZMod p :=
  fFam xyz.2.2 xyz.1 + B₂ xyz.2.2 xyz.2.1

/-- Definitional unfolding of `pelenGMMF`. -/
lemma pelenGMMF_def [AddCommGroup V₂] [Module (ZMod p) V₂]
    (B₂ : LinearMap.BilinForm (ZMod p) V₂) (fFam : V₂ → V₁ → ZMod p)
    (x : V₁) (y z : V₂) :
    pelenGMMF B₂ fFam (x, y, z) = fFam z x + B₂ z y :=
  rfl

/-- Relation between `pelenGMMF` and `BooleanFunction.gmmfFun` via coordinate swap
$(x, y, z) \mapsto (x, z, y)$. -/
lemma pelenGMMF_eq_gmmfFun [AddCommGroup V₂] [Module (ZMod p) V₂]
    (B₂ : LinearMap.BilinForm (ZMod p) V₂) (fFam : V₂ → V₁ → ZMod p)
    (x : V₁) (y z : V₂) :
    pelenGMMF B₂ fFam (x, y, z) =
      gmmfFun B₂ (fun _ ↦ Equiv.refl V₂) (fun a b ↦ fFam b a) (x, z, y) := by
  simp [pelenGMMF, gmmfFun_def, add_comm]

/-- Fiber index set $W^+(F) := \{z \in V_2 \mid f^{(z)} \text{ is of type } (+)\}$. -/
def gmmfPosIndexSet [AddCommGroup V₁] [Module (ZMod p) V₁] [Fintype V₁]
    (B₁ : LinearMap.BilinForm (ZMod p) V₁) (fFam : V₂ → V₁ → ZMod p) : Set V₂ :=
  {z : V₂ | IsBentTypePlus B₁ (fFam z)}

/-- Fiber index set $W^-(F) := \{z \in V_2 \mid f^{(z)} \text{ is of type } (-)\}$. -/
def gmmfNegIndexSet [AddCommGroup V₁] [Module (ZMod p) V₁] [Fintype V₁]
    (B₁ : LinearMap.BilinForm (ZMod p) V₁) (fFam : V₂ → V₁ → ZMod p) : Set V₂ :=
  {z : V₂ | IsBentTypeMinus B₁ (fFam z)}

/-- Membership characterization for `gmmfPosIndexSet`. -/
@[simp, grind =]
lemma mem_gmmfPosIndexSet_iff [AddCommGroup V₁] [Module (ZMod p) V₁] [Fintype V₁]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {fFam : V₂ → V₁ → ZMod p}
    {z : V₂} :
    z ∈ gmmfPosIndexSet B₁ fFam ↔ IsBentTypePlus B₁ (fFam z) :=
  Iff.rfl

/-- Membership characterization for `gmmfNegIndexSet`. -/
@[simp, grind =]
lemma mem_gmmfNegIndexSet_iff [AddCommGroup V₁] [Module (ZMod p) V₁] [Fintype V₁]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {fFam : V₂ → V₁ → ZMod p}
    {z : V₂} :
    z ∈ gmmfNegIndexSet B₁ fFam ↔ IsBentTypeMinus B₁ (fFam z) :=
  Iff.rfl

end PelenGMMFDefs

section PelenGMMF

variable {p : ℕ} {V₁ V₂ : Type*}
  [AddCommGroup V₁] [Module (ZMod p) V₁] [Fintype V₁]
  [AddCommGroup V₂] [Module (ZMod p) V₂] [Fintype V₂]

omit [Fintype V₁] [Fintype V₂] in
private lemma finrank_submodule_prod [Fact p.Prime] [Finite V₁] [Finite V₂]
    (W₁ : Submodule (ZMod p) V₁) (W₂ : Submodule (ZMod p) V₂) :
    Module.finrank (ZMod p) (W₁.prod W₂) =
      Module.finrank (ZMod p) W₁ + Module.finrank (ZMod p) W₂ := by
  let e : (W₁ × W₂) ≃ₗ[ZMod p] W₁.prod W₂ :=
    { toFun := fun x ↦ ⟨(x.1.1, x.2.1), ⟨x.1.2, x.2.2⟩⟩
      invFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [← LinearEquiv.finrank_eq e, Module.finrank_prod]

/-- Walsh transform of `pelenGMMF`:
$\widehat{F}(\alpha, \beta, \gamma) =
|V_2|\,\zeta_p^{-B_2(\gamma, \beta)}\,\widehat{f^{(\beta)}}(\alpha)$. -/
theorem paryWalshTransform_pelenGMMF [Fact p.Prime]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {B₂ : LinearMap.BilinForm (ZMod p) V₂}
    (hB₂_nd : B₂.Nondegenerate) (fFam : V₂ → V₁ → ZMod p) (α : V₁) (β γ : V₂) :
    paryWalshTransform (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam) (α, β, γ) =
      (Fintype.card V₂ : ℂ) * pRootOfUnityZMod p (-B₂ γ β) *
        paryWalshTransform B₁ (fFam β) α := by
  have heq :
      paryWalshTransform (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam) (α, β, γ) =
        paryWalshTransform (B₁.prod (B₂.prod B₂))
          (gmmfFun B₂ (fun _ ↦ Equiv.refl V₂) (fun a b ↦ fFam b a)) (α, γ, β) := by
    rw [paryWalshTransform_def, paryWalshTransform_def]
    refine Finset.sum_bij (fun xyz _ ↦ (xyz.1, xyz.2.2, xyz.2.1))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ h ↦ ?_)
      (fun xyz _ ↦ ⟨(xyz.1, xyz.2.2, xyz.2.1), Finset.mem_univ _, by ext <;> rfl⟩)
      (fun xyz _ ↦ ?_)
    · rcases a₁ with ⟨x₁, y₁, z₁⟩
      rcases a₂ with ⟨x₂, y₂, z₂⟩
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)
    · simp only [LinearMap.BilinForm.prod_apply, pelenGMMF, gmmfFun_def, Equiv.refl_apply]
      congr 1
      ring
  have hshift :
      paryWalshTransform B₁ (fun x ↦ fFam β x - B₂ γ β) α =
        pRootOfUnityZMod p (-B₂ γ β) * paryWalshTransform B₁ (fFam β) α := by
    rw [paryWalshTransform_def, paryWalshTransform_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← pRootOfUnityZMod_add]
    congr 1
    ring
  rw [heq, paryWalshTransform_gmmfFun B₁ hB₂_nd]
  simp only [Equiv.refl_symm, Equiv.refl_apply]
  rw [hshift, card_eq_pow_finrank (p := p), Nat.cast_pow, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  ring

/-- Bentness, KSW sign, and dual formula $F^*(x, y, z) = (f^{(y)})^*(x) - B_2(y, z)$ for
`pelenGMMF` when $B_2$ is symmetric and nondegenerate. -/
theorem pelenGMMF_bent_and_dual [Fact p.Prime] (hp2 : p ≠ 2)
    [FiniteDimensional (ZMod p) V₁] [FiniteDimensional (ZMod p) V₂]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {B₂ : LinearMap.BilinForm (ZMod p) V₂}
    (hB₂_symm : B₂.IsSymm) (hB₂_nd : B₂.Nondegenerate) {fFam : V₂ → V₁ → ZMod p}
    (hf : ∀ z : V₂, IsPAryBent B₁ (fFam z)) :
    IsPAryBent (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam) ∧
      (∀ (α : V₁) (β γ : V₂),
        paryBentSign (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam) (α, β, γ) =
          paryBentSign B₁ (fFam β) α) ∧
      (∀ (x : V₁) (y z : V₂),
        paryBentDual (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam) (x, y, z) =
          paryBentDual B₁ (fFam y) x - B₂ y z) := by
  have hp : p.Prime := Fact.out
  let n₁ := Module.finrank (ZMod p) V₁
  let n₂ := Module.finrank (ZMod p) V₂
  have hksw_at (α : V₁) (β γ : V₂) :
      paryWalshTransform (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam) (α, β, γ) =
        (if paryBentSign B₁ (fFam β) α then 1 else -1) *
          kswBaseFactor p (Module.finrank (ZMod p) (V₁ × V₂ × V₂)) *
          Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) (V₁ × V₂ × V₂) : ℝ) / 2)) *
          pRootOfUnityZMod p (paryBentDual B₁ (fFam β) α - B₂ β γ) := by
    rw [paryWalshTransform_pelenGMMF hB₂_nd fFam α β γ,
      paryWalshTransform_eq_ksw hp2 (hf β) α]
    have hcard : (Fintype.card V₂ : ℂ) = Complex.ofReal ((p : ℝ) ^ n₂) := by
      rw [card_eq_pow_finrank (p := p), Nat.cast_pow, Complex.ofReal_pow, Complex.ofReal_natCast]
    have hfinrank : Module.finrank (ZMod p) (V₁ × V₂ × V₂) = n₁ + 2 * n₂ := by
      rw [Module.finrank_prod, Module.finrank_prod]
      ring
    have hkb : kswBaseFactor p (n₁ + 2 * n₂) = kswBaseFactor p n₁ :=
      kswBaseFactor_add_two_mul (Nat.odd_iff.mp (hp.odd_of_ne_two hp2)) n₁ n₂
    have hrpow :
        Complex.ofReal ((p : ℝ) ^ (n₂ : ℝ)) *
          Complex.ofReal ((p : ℝ) ^ ((n₁ : ℝ) / 2)) =
          Complex.ofReal ((p : ℝ) ^ (((n₁ + 2 * n₂ : ℕ) : ℝ) / 2)) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (Nat.cast_pos.mpr hp.pos)]
      congr 2
      push_cast
      ring
    rw [hcard, hfinrank, hkb, ← Real.rpow_natCast]
    have hroot :
        pRootOfUnityZMod p (-B₂ γ β) * pRootOfUnityZMod p (paryBentDual B₁ (fFam β) α) =
          pRootOfUnityZMod p (paryBentDual B₁ (fFam β) α - B₂ β γ) := by
      rw [← pRootOfUnityZMod_add, hB₂_symm.eq γ β, add_comm, ← sub_eq_add_neg]
    have hmul :
        Complex.ofReal ((p : ℝ) ^ (n₂ : ℝ)) * pRootOfUnityZMod p (-B₂ γ β) *
            ((if paryBentSign B₁ (fFam β) α then 1 else -1) * kswBaseFactor p n₁ *
              Complex.ofReal ((p : ℝ) ^ ((n₁ : ℝ) / 2)) *
              pRootOfUnityZMod p (paryBentDual B₁ (fFam β) α)) =
          (if paryBentSign B₁ (fFam β) α then 1 else -1) * kswBaseFactor p n₁ *
            (Complex.ofReal ((p : ℝ) ^ (n₂ : ℝ)) *
              Complex.ofReal ((p : ℝ) ^ ((n₁ : ℝ) / 2))) *
            (pRootOfUnityZMod p (-B₂ γ β) *
              pRootOfUnityZMod p (paryBentDual B₁ (fFam β) α)) := by ring
    rw [hmul, hrpow, hroot]
  have hbent : IsPAryBent (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam) := by
    rintro ⟨α, β, γ⟩
    rw [hksw_at α β γ]
    have hs_norm : ‖(if paryBentSign B₁ (fFam β) α then (1 : ℂ) else -1)‖ = 1 := by
      cases paryBentSign B₁ (fFam β) α <;> simp
    rw [norm_mul, norm_mul, norm_mul, hs_norm, one_mul, norm_kswBaseFactor, one_mul,
      Complex.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _), norm_pRootOfUnityZMod,
      mul_one]
  exact ⟨hbent,
    fun α β γ ↦ (eq_paryBentSign_and_paryBentDual_of_eq hp2 (hksw_at α β γ)).1,
    fun x y z ↦ (eq_paryBentSign_and_paryBentDual_of_eq hp2 (hksw_at x y z)).2⟩

/-- Weak regularity and non-weak regularity characterization for `pelenGMMF`. -/
theorem pelenGMMF_weaklyRegular_iff [Fact p.Prime] (hp2 : p ≠ 2)
    [FiniteDimensional (ZMod p) V₁] [FiniteDimensional (ZMod p) V₂]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {B₂ : LinearMap.BilinForm (ZMod p) V₂}
    (hB₂_symm : B₂.IsSymm) (hB₂_nd : B₂.Nondegenerate) {fFam : V₂ → V₁ → ZMod p}
    (hf : ∀ z : V₂, IsPAryBent B₁ (fFam z)) :
    IsWeaklyRegularBent (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam) ↔
      ∃ s : Bool, ∀ (z : V₂) (α : V₁), paryBentSign B₁ (fFam z) α = s := by
  obtain ⟨hbent, hsign, _⟩ := pelenGMMF_bent_and_dual hp2 hB₂_symm hB₂_nd hf
  rw [isWeaklyRegularBent_iff]
  refine ⟨fun ⟨_, s, hs⟩ ↦ ⟨s, fun z α ↦ ?_⟩, fun ⟨s, hs⟩ ↦ ⟨hbent, s, fun ⟨α, β, γ⟩ ↦ ?_⟩⟩
  · simpa [hsign] using hs (α, z, 0)
  · rw [hsign]
    exact hs β α

/-- Non-weak regularity of `pelenGMMF`: when every $f^{(z)}$ is bent, $F$ is
non-weakly regular iff either some $f^{(z)}$ is non-weakly regular or two fibers $f^{(z_1)}$,
$f^{(z_2)}$ have different KSW signs. -/
theorem pelenGMMF_nonWeaklyRegular_iff [Fact p.Prime] (hp2 : p ≠ 2)
    [FiniteDimensional (ZMod p) V₁] [FiniteDimensional (ZMod p) V₂]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {B₂ : LinearMap.BilinForm (ZMod p) V₂}
    (hB₂_symm : B₂.IsSymm) (hB₂_nd : B₂.Nondegenerate) {fFam : V₂ → V₁ → ZMod p}
    (hf : ∀ z : V₂, IsPAryBent B₁ (fFam z)) :
    IsNonWeaklyRegularBent (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam) ↔
      (∃ z : V₂, IsNonWeaklyRegularBent B₁ (fFam z)) ∨
        ∃ (z₁ z₂ : V₂) (α₁ α₂ : V₁),
          paryBentSign B₁ (fFam z₁) α₁ ≠ paryBentSign B₁ (fFam z₂) α₂ := by
  obtain ⟨hbent, _, _⟩ := pelenGMMF_bent_and_dual hp2 hB₂_symm hB₂_nd hf
  rw [isNonWeaklyRegularBent_iff, pelenGMMF_weaklyRegular_iff hp2 hB₂_symm hB₂_nd hf]
  simp only [hbent, true_and, not_exists]
  refine ⟨fun hnot ↦ ?_, fun hor s hall ↦ ?_⟩
  · by_cases hwr_all : ∀ z : V₂, IsWeaklyRegularBent B₁ (fFam z)
    · right
      have h0 := hnot (paryBentSign B₁ (fFam 0) 0)
      simp only [not_forall] at h0
      obtain ⟨z₁, α₁, h1⟩ := h0
      exact ⟨0, z₁, 0, α₁, Ne.symm h1⟩
    · simp only [not_forall] at hwr_all
      obtain ⟨z, hz⟩ := hwr_all
      exact Or.inl ⟨z, isNonWeaklyRegularBent_iff.mpr ⟨hf z, hz⟩⟩
  · rcases hor with ⟨z, hz⟩ | ⟨z₁, z₂, α₁, α₂, hne⟩
    · exact hz.2 ⟨hf z, s, hall z⟩
    · exact hne ((hall z₁ α₁).trans (hall z₂ α₂).symm)

/-- Positive sign set $B_+(F) = V_1 \times W^+(F) \times V_2$ when every
$f^{(z)}$ is weakly regular bent. -/
theorem pelenGMMF_posSet_eq [Fact p.Prime] (hp2 : p ≠ 2)
    [FiniteDimensional (ZMod p) V₁] [FiniteDimensional (ZMod p) V₂]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {B₂ : LinearMap.BilinForm (ZMod p) V₂}
    (hB₂_symm : B₂.IsSymm) (hB₂_nd : B₂.Nondegenerate) {fFam : V₂ → V₁ → ZMod p}
    (hf : ∀ z : V₂, IsWeaklyRegularBent B₁ (fFam z)) :
    paryBentPosSet (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam) =
      {xyz : V₁ × V₂ × V₂ | xyz.2.1 ∈ gmmfPosIndexSet B₁ fFam} := by
  obtain ⟨_, hsign, _⟩ := pelenGMMF_bent_and_dual hp2 hB₂_symm hB₂_nd (fun z ↦ (hf z).1)
  ext ⟨α, β, γ⟩
  simp only [mem_paryBentPosSet_iff, hsign, Set.mem_ofPred_eq, mem_gmmfPosIndexSet_iff,
    isBentTypePlus_iff, (hf β).1, true_and]
  obtain ⟨_, s, hs⟩ := hf β
  rw [hs α, hs 0]

/-- Negative sign set $B_-(F) = V_1 \times W^-(F) \times V_2$ when every
$f^{(z)}$ is weakly regular bent. -/
theorem pelenGMMF_negSet_eq [Fact p.Prime] (hp2 : p ≠ 2)
    [FiniteDimensional (ZMod p) V₁] [FiniteDimensional (ZMod p) V₂]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {B₂ : LinearMap.BilinForm (ZMod p) V₂}
    (hB₂_symm : B₂.IsSymm) (hB₂_nd : B₂.Nondegenerate) {fFam : V₂ → V₁ → ZMod p}
    (hf : ∀ z : V₂, IsWeaklyRegularBent B₁ (fFam z)) :
    paryBentNegSet (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam) =
      {xyz : V₁ × V₂ × V₂ | xyz.2.1 ∈ gmmfNegIndexSet B₁ fFam} := by
  obtain ⟨_, hsign, _⟩ := pelenGMMF_bent_and_dual hp2 hB₂_symm hB₂_nd (fun z ↦ (hf z).1)
  ext ⟨α, β, γ⟩
  simp only [mem_paryBentNegSet_iff, hsign, Set.mem_ofPred_eq, mem_gmmfNegIndexSet_iff,
    isBentTypeMinus_iff, (hf β).1, true_and]
  obtain ⟨_, s, hs⟩ := hf β
  rw [hs α, hs 0]

/-- Dual-bentness criterion for `pelenGMMF`: when $B_2$ is symmetric and
nondegenerate and each $f^{(z)}$ is bent, $F$ is dual-bent iff $(f^{(y)})^*$ is bent for all
$y \in V_2$. -/
theorem pelenGMMF_dualBent_iff [Fact p.Prime] (hp2 : p ≠ 2)
    [FiniteDimensional (ZMod p) V₁] [FiniteDimensional (ZMod p) V₂]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {B₂ : LinearMap.BilinForm (ZMod p) V₂}
    (hB₂_symm : B₂.IsSymm) (hB₂_nd : B₂.Nondegenerate) {fFam : V₂ → V₁ → ZMod p}
    (hf : ∀ z : V₂, IsPAryBent B₁ (fFam z)) :
    IsPAryDualBent (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam) ↔
      ∀ y : V₂, IsPAryBent B₁ (paryBentDual B₁ (fFam y)) := by
  obtain ⟨hbent, _, hdual⟩ := pelenGMMF_bent_and_dual hp2 hB₂_symm hB₂_nd hf
  have hdual_eq :
      paryBentDual (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam) =
        gmmfFun B₂ (fun _ ↦ Equiv.neg V₂) (fun x y ↦ paryBentDual B₁ (fFam y) x) := by
    ext ⟨x, y, z⟩
    rw [hdual x y z, gmmfFun_def]
    simp [map_neg, LinearMap.neg_apply, add_comm, sub_eq_add_neg]
  rw [isPAryDualBent_iff, hdual_eq]
  refine ⟨fun ⟨_, hgb⟩ y α ↦ ?_, fun hfb ↦ ⟨hbent, ?_⟩⟩
  · have hwalsh := paryWalshTransform_gmmfFun B₁ hB₂_nd (fun _ ↦ Equiv.neg V₂)
      (fun x y ↦ paryBentDual B₁ (fFam y) x) α 0 (-y)
    simp only [Equiv.neg_symm, Equiv.neg_apply, neg_neg, map_zero, LinearMap.zero_apply,
      sub_zero] at hwalsh
    have hnorm := hgb (α, 0, -y)
    rw [hwalsh, norm_mul, Complex.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg p) _),
      Module.finrank_prod, Module.finrank_prod] at hnorm
    have hp : p.Prime := Fact.out
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hrpow :
        (p : ℝ) ^ (((Module.finrank (ZMod p) V₁ +
          (Module.finrank (ZMod p) V₂ + Module.finrank (ZMod p) V₂) : ℕ) : ℝ) / 2) =
          (p : ℝ) ^ Module.finrank (ZMod p) V₂ *
            (p : ℝ) ^ ((Module.finrank (ZMod p) V₁ : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hp_pos]
      congr 1
      push_cast
      ring
    rw [hrpow] at hnorm
    exact mul_left_cancel₀ (pow_ne_zero _ hp_pos.ne') hnorm
  · refine isPAryBent_gmmfFun hB₂_nd (φ := fun _ ↦ Equiv.neg V₂)
      (h := fun x y ↦ paryBentDual B₁ (fFam y) x) fun β γ ↦ ?_
    simp only [Equiv.neg_symm, Equiv.neg_apply, sub_eq_add_neg]
    exact (isPAryBent_add_const hp2 (hfb (-γ)) (-B₂ β (-γ))).1

/-- When every $f^{(z)}$ is weakly regular bent on a symmetric nondegenerate $(V_1, B_1)$ and
$(V_2, B_2)$, the GMMF function `pelenGMMF B₂ fFam` is dual-bent. -/
theorem pelenGMMF_dualBent_of_weaklyRegular [Fact p.Prime] (hp2 : p ≠ 2)
    [FiniteDimensional (ZMod p) V₁] [FiniteDimensional (ZMod p) V₂]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {B₂ : LinearMap.BilinForm (ZMod p) V₂}
    (hB₁_symm : B₁.IsSymm) (hB₁_nd : B₁.Nondegenerate)
    (hB₂_symm : B₂.IsSymm) (hB₂_nd : B₂.Nondegenerate) {fFam : V₂ → V₁ → ZMod p}
    (hf : ∀ z : V₂, IsWeaklyRegularBent B₁ (fFam z)) :
    IsPAryDualBent (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam) :=
  (pelenGMMF_dualBent_iff hp2 hB₂_symm hB₂_nd (fun z ↦ (hf z).1)).mpr
    (fun y ↦ (hf y).dual hp2 hB₁_symm hB₁_nd |>.1)

/-- Walsh transform of $F^*$ for `pelenGMMF`:
$\widehat{F^*}(\alpha, \beta, \gamma) =
|V_2|\,\zeta_p^{B_2(\gamma, \beta)}\,\widehat{(f^{(-\gamma)})^*}(\alpha)$. -/
theorem paryWalshTransform_pelenGMMF_dual [Fact p.Prime] (hp2 : p ≠ 2)
    [FiniteDimensional (ZMod p) V₁] [FiniteDimensional (ZMod p) V₂]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {B₂ : LinearMap.BilinForm (ZMod p) V₂}
    (hB₂_symm : B₂.IsSymm) (hB₂_nd : B₂.Nondegenerate) {fFam : V₂ → V₁ → ZMod p}
    (hf : ∀ z : V₂, IsPAryBent B₁ (fFam z)) (α : V₁) (β γ : V₂) :
    paryWalshTransform (B₁.prod (B₂.prod B₂))
        (paryBentDual (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam)) (α, β, γ) =
      (Fintype.card V₂ : ℂ) * pRootOfUnityZMod p (B₂ γ β) *
        paryWalshTransform B₁ (paryBentDual B₁ (fFam (-γ))) α := by
  obtain ⟨_, _, hdual⟩ := pelenGMMF_bent_and_dual hp2 hB₂_symm hB₂_nd hf
  have hdual_eq :
      paryBentDual (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam) =
        gmmfFun B₂ (fun _ ↦ Equiv.neg V₂) (fun x y ↦ paryBentDual B₁ (fFam y) x) := by
    ext ⟨x, y, z⟩
    rw [hdual x y z, gmmfFun_def]
    simp [map_neg, LinearMap.neg_apply, add_comm, sub_eq_add_neg]
  rw [hdual_eq, paryWalshTransform_gmmfFun B₁ hB₂_nd]
  simp only [Equiv.neg_symm, Equiv.neg_apply]
  have hinner :
      paryWalshTransform B₁ (fun x ↦ paryBentDual B₁ (fFam (-γ)) x - B₂ β (-γ)) α =
        pRootOfUnityZMod p (B₂ γ β) * paryWalshTransform B₁ (paryBentDual B₁ (fFam (-γ))) α := by
    rw [paryWalshTransform_def, paryWalshTransform_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← pRootOfUnityZMod_add, map_neg (B₂ β) γ, hB₂_symm.eq β γ]
    congr 1
    ring
  rw [hinner, card_eq_pow_finrank (p := p), Nat.cast_pow, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  ring

/-- Sign sets $B_+(F^*)$ and $B_-(F^*)$ for `pelenGMMF`:
when $p^{\dim V_1} \equiv 1 \pmod 4$, $B_\pm(F^*) = V_1 \times V_2 \times (-W^\pm(F))$;
when $p^{\dim V_1} \equiv 3 \pmod 4$, $B_\pm(F^*) = V_1 \times V_2 \times (-W^\mp(F))$. -/
theorem pelenGMMF_dual_posSet_negSet [Fact p.Prime] (hp2 : p ≠ 2)
    [FiniteDimensional (ZMod p) V₁] [FiniteDimensional (ZMod p) V₂]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {B₂ : LinearMap.BilinForm (ZMod p) V₂}
    (hB₁_symm : B₁.IsSymm) (hB₁_nd : B₁.Nondegenerate)
    (hB₂_symm : B₂.IsSymm) (hB₂_nd : B₂.Nondegenerate) {fFam : V₂ → V₁ → ZMod p}
    (hf : ∀ z : V₂, IsWeaklyRegularBent B₁ (fFam z)) :
    (p ^ Module.finrank (ZMod p) V₁ % 4 = 1 →
      paryBentPosSet (B₁.prod (B₂.prod B₂))
          (paryBentDual (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam)) =
        {xyz : V₁ × V₂ × V₂ | -xyz.2.2 ∈ gmmfPosIndexSet B₁ fFam} ∧
      paryBentNegSet (B₁.prod (B₂.prod B₂))
          (paryBentDual (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam)) =
        {xyz : V₁ × V₂ × V₂ | -xyz.2.2 ∈ gmmfNegIndexSet B₁ fFam}) ∧
    (p ^ Module.finrank (ZMod p) V₁ % 4 ≠ 1 →
      paryBentPosSet (B₁.prod (B₂.prod B₂))
          (paryBentDual (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam)) =
        {xyz : V₁ × V₂ × V₂ | -xyz.2.2 ∈ gmmfNegIndexSet B₁ fFam} ∧
      paryBentNegSet (B₁.prod (B₂.prod B₂))
          (paryBentDual (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam)) =
        {xyz : V₁ × V₂ × V₂ | -xyz.2.2 ∈ gmmfPosIndexSet B₁ fFam}) := by
  have hp : p.Prime := Fact.out
  let n₁ := Module.finrank (ZMod p) V₁
  let n₂ := Module.finrank (ZMod p) V₂
  have hsign_dual (α : V₁) (β γ : V₂) :
      paryBentSign (B₁.prod (B₂.prod B₂))
          (paryBentDual (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam)) (α, β, γ) =
        paryBentSign B₁ (paryBentDual B₁ (fFam (-γ))) α := by
    have h1 := paryWalshTransform_pelenGMMF_dual hp2 hB₂_symm hB₂_nd (fun z ↦ (hf z).1) α β γ
    have hd_fib := (hf (-γ)).dual hp2 hB₁_symm hB₁_nd
    rw [paryWalshTransform_eq_ksw hp2 hd_fib.1 α] at h1
    have hcard : (Fintype.card V₂ : ℂ) = Complex.ofReal ((p : ℝ) ^ n₂) := by
      rw [card_eq_pow_finrank (p := p), Nat.cast_pow, Complex.ofReal_pow, Complex.ofReal_natCast]
    have hfinrank : Module.finrank (ZMod p) (V₁ × V₂ × V₂) = n₁ + 2 * n₂ := by
      rw [Module.finrank_prod, Module.finrank_prod]; ring
    have hkb : kswBaseFactor p (n₁ + 2 * n₂) = kswBaseFactor p n₁ :=
      kswBaseFactor_add_two_mul (Nat.odd_iff.mp (hp.odd_of_ne_two hp2)) n₁ n₂
    have hrpow :
        Complex.ofReal ((p : ℝ) ^ (n₂ : ℝ)) * Complex.ofReal ((p : ℝ) ^ ((n₁ : ℝ) / 2)) =
          Complex.ofReal ((p : ℝ) ^ (((n₁ + 2 * n₂ : ℕ) : ℝ) / 2)) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (Nat.cast_pos.mpr hp.pos)]
      congr 2; push_cast; ring
    have heq :
        paryWalshTransform (B₁.prod (B₂.prod B₂))
            (paryBentDual (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam)) (α, β, γ) =
          (if paryBentSign B₁ (paryBentDual B₁ (fFam (-γ))) α then 1 else -1) *
            kswBaseFactor p (Module.finrank (ZMod p) (V₁ × V₂ × V₂)) *
            Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) (V₁ × V₂ × V₂) : ℝ) / 2)) *
            pRootOfUnityZMod p (paryBentDual B₁ (paryBentDual B₁ (fFam (-γ))) α + B₂ γ β) := by
      rw [h1, hcard, hfinrank, hkb, ← Real.rpow_natCast]
      have hmul :
          Complex.ofReal ((p : ℝ) ^ (n₂ : ℝ)) * pRootOfUnityZMod p (B₂ γ β) *
              ((if paryBentSign B₁ (paryBentDual B₁ (fFam (-γ))) α then 1 else -1) *
                kswBaseFactor p n₁ * Complex.ofReal ((p : ℝ) ^ ((n₁ : ℝ) / 2)) *
                pRootOfUnityZMod p (paryBentDual B₁ (paryBentDual B₁ (fFam (-γ))) α)) =
            (if paryBentSign B₁ (paryBentDual B₁ (fFam (-γ))) α then 1 else -1) *
              kswBaseFactor p n₁ *
              (Complex.ofReal ((p : ℝ) ^ (n₂ : ℝ)) *
                Complex.ofReal ((p : ℝ) ^ ((n₁ : ℝ) / 2))) *
              (pRootOfUnityZMod p (paryBentDual B₁ (paryBentDual B₁ (fFam (-γ))) α) *
                pRootOfUnityZMod p (B₂ γ β)) := by ring
      rw [hmul, hrpow, ← pRootOfUnityZMod_add]
    exact (eq_paryBentSign_and_paryBentDual_of_eq hp2 heq).1
  have hfib_sign (z : V₂) (α : V₁) :
      paryBentSign B₁ (paryBentDual B₁ (fFam z)) α =
        if p ^ n₁ % 4 = 1 then paryBentSign B₁ (fFam z) 0 else !(paryBentSign B₁ (fFam z) 0) := by
    have hd_wr := (hf z).dual hp2 hB₁_symm hB₁_nd
    obtain ⟨_, s_d, hs_d⟩ := hd_wr
    rw [hs_d α]
    have hinv0 := sum_pRootOfUnityZMod_mul_paryWalshTransform hB₁_symm hB₁_nd (fFam z) 0
    simp only [map_zero, pRootOfUnityZMod_zero, one_mul] at hinv0
    obtain ⟨_, s_f, hs_f⟩ := hf z
    have hsum_f :
        (∑ x : V₁, paryWalshTransform B₁ (fFam z) x) =
          (if s_f then 1 else -1) * kswBaseFactor p n₁ *
            Complex.ofReal ((p : ℝ) ^ ((n₁ : ℝ) / 2)) *
            paryWalshTransform B₁ (paryBentDual B₁ (fFam z)) 0 := by
      rw [paryWalshTransform_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [paryWalshTransform_eq_ksw hp2 (hf z).1 x, hs_f x]
      simp only [map_zero, LinearMap.zero_apply, sub_zero]
      ring
    rw [hsum_f] at hinv0
    have hcard1 : (Fintype.card V₁ : ℂ) =
        Complex.ofReal ((p : ℝ) ^ ((n₁ : ℝ) / 2)) *
          Complex.ofReal ((p : ℝ) ^ ((n₁ : ℝ) / 2)) := by
      rw [card_eq_pow_finrank (p := p), ← Complex.ofReal_mul,
        ← Real.rpow_add (Nat.cast_pos.mpr hp.pos)]
      have hhalf : (n₁ : ℝ) / 2 + (n₁ : ℝ) / 2 = (n₁ : ℝ) := add_halves _
      rw [hhalf, Real.rpow_natCast]
      norm_cast
    have hrpow_ne : Complex.ofReal ((p : ℝ) ^ ((n₁ : ℝ) / 2)) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _).ne'
    have hs_f_ne : (if s_f then (1 : ℂ) else -1) ≠ 0 := by cases s_f <;> norm_num
    have hkb_ne : kswBaseFactor p n₁ ≠ 0 := by
      rw [kswBaseFactor_def]; split_ifs <;> simp [Complex.I_ne_zero]
    have hw_dual0 :
        paryWalshTransform B₁ (paryBentDual B₁ (fFam z)) 0 =
          ((if s_f then 1 else -1) * (kswBaseFactor p n₁)⁻¹) *
            Complex.ofReal ((p : ℝ) ^ ((n₁ : ℝ) / 2)) *
            pRootOfUnityZMod p (fFam z 0) := by
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hs_f_ne hkb_ne) hrpow_ne)
      rw [hinv0, hcard1]
      have hsq : (if s_f then (1 : ℂ) else -1) * (if s_f then (1 : ℂ) else -1) = 1 := by
        cases s_f <;> norm_num
      have hkb_inv : kswBaseFactor p n₁ * (kswBaseFactor p n₁)⁻¹ = 1 := mul_inv_cancel₀ hkb_ne
      have hmul :
          (if s_f then 1 else -1) * kswBaseFactor p n₁ *
              Complex.ofReal ((p : ℝ) ^ ((n₁ : ℝ) / 2)) *
              ((if s_f then 1 else -1) * (kswBaseFactor p n₁)⁻¹ *
                Complex.ofReal ((p : ℝ) ^ ((n₁ : ℝ) / 2)) * pRootOfUnityZMod p (fFam z 0)) =
            ((if s_f then 1 else -1) * (if s_f then 1 else -1)) *
              (kswBaseFactor p n₁ * (kswBaseFactor p n₁)⁻¹) *
              (Complex.ofReal ((p : ℝ) ^ ((n₁ : ℝ) / 2)) *
                Complex.ofReal ((p : ℝ) ^ ((n₁ : ℝ) / 2))) *
              pRootOfUnityZMod p (fFam z 0) := by ring
      rw [hmul, hsq, hkb_inv, one_mul, one_mul]
    have hsf0 : s_f = paryBentSign B₁ (fFam z) 0 := (hs_f 0).symm
    by_cases hmod : p ^ n₁ % 4 = 1
    · have hkb1 : kswBaseFactor p n₁ = 1 := by simp [kswBaseFactor_def, hmod]
      have hw' :
          paryWalshTransform B₁ (paryBentDual B₁ (fFam z)) 0 =
            (if s_f then 1 else -1) * kswBaseFactor p n₁ *
              Complex.ofReal ((p : ℝ) ^ ((n₁ : ℝ) / 2)) *
              pRootOfUnityZMod p (fFam z 0) := by
        rw [hw_dual0, hkb1, inv_one]
      have hs_eq := (eq_paryBentSign_and_paryBentDual_of_eq hp2 hw').1
      simp only [hmod, ↓reduceIte, ← hsf0]
      exact (hs_d 0).symm.trans hs_eq
    · have hkbI : kswBaseFactor p n₁ = Complex.I := by simp [kswBaseFactor_def, hmod]
      have hinvI : (Complex.I)⁻¹ = -Complex.I := by simp
      have hneg_ite : -(if s_f then (1 : ℂ) else -1) = (if !s_f then 1 else -1) := by
        cases s_f <;> simp
      have hw' :
          paryWalshTransform B₁ (paryBentDual B₁ (fFam z)) 0 =
            (if !s_f then 1 else -1) * kswBaseFactor p n₁ *
              Complex.ofReal ((p : ℝ) ^ ((n₁ : ℝ) / 2)) *
              pRootOfUnityZMod p (fFam z 0) := by
        rw [hw_dual0, hkbI, hinvI, mul_neg, ← neg_mul, hneg_ite]
      have hs_eq := (eq_paryBentSign_and_paryBentDual_of_eq hp2 hw').1
      simp only [hmod, ↓reduceIte, ← hsf0]
      exact (hs_d 0).symm.trans hs_eq
  refine ⟨fun hmod ↦ ?_, fun hmod ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · ext ⟨α, β, γ⟩
      simp only [mem_paryBentPosSet_iff, hsign_dual α β γ, hfib_sign (-γ) α, n₁, hmod, ↓reduceIte,
        Set.mem_ofPred_eq, mem_gmmfPosIndexSet_iff, isBentTypePlus_iff, (hf (-γ)).1, true_and]
    · ext ⟨α, β, γ⟩
      simp only [mem_paryBentNegSet_iff, hsign_dual α β γ, hfib_sign (-γ) α, n₁, hmod, ↓reduceIte,
        Set.mem_ofPred_eq, mem_gmmfNegIndexSet_iff, isBentTypeMinus_iff, (hf (-γ)).1, true_and]
  · refine ⟨?_, ?_⟩
    · ext ⟨α, β, γ⟩
      simp only [mem_paryBentPosSet_iff, hsign_dual α β γ, hfib_sign (-γ) α, n₁, hmod, ↓reduceIte,
        Set.mem_ofPred_eq, mem_gmmfNegIndexSet_iff, isBentTypeMinus_iff, (hf (-γ)).1, true_and]
      cases paryBentSign B₁ (fFam (-γ)) 0 <;> simp
    · ext ⟨α, β, γ⟩
      simp only [mem_paryBentNegSet_iff, hsign_dual α β γ, hfib_sign (-γ) α, n₁, hmod, ↓reduceIte,
        Set.mem_ofPred_eq, mem_gmmfPosIndexSet_iff, isBentTypePlus_iff, (hf (-γ)).1, true_and]
      cases paryBentSign B₁ (fFam (-γ)) 0 <;> simp

/-- Submodule structure of $B_+(F)$ for `pelenGMMF`: if $W^+(F) = U$ for a non-degenerate
submodule $U \le V_2$ and $B_1, B_2$ are symmetric nondegenerate, then $B_+(F)$ is the
non-degenerate submodule $\top \times U \times \top$ of dimension $\dim V_1 + \dim U + \dim V_2$. -/
theorem pelenGMMF_posSet_submodule [Fact p.Prime] (hp2 : p ≠ 2)
    [FiniteDimensional (ZMod p) V₁] [FiniteDimensional (ZMod p) V₂]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {B₂ : LinearMap.BilinForm (ZMod p) V₂}
    (hB₁_symm : B₁.IsSymm) (hB₁_nd : B₁.Nondegenerate)
    (hB₂_symm : B₂.IsSymm) (hB₂_nd : B₂.Nondegenerate)
    {fFam : V₂ → V₁ → ZMod p} (hf : ∀ z : V₂, IsWeaklyRegularBent B₁ (fFam z))
    {U : Submodule (ZMod p) V₂} (hU_eq : (U : Set V₂) = gmmfPosIndexSet B₁ fFam)
    (hU_nd : IsNonDegenerateSubspace B₂ U) :
    let W : Submodule (ZMod p) (V₁ × V₂ × V₂) :=
      (⊤ : Submodule (ZMod p) V₁).prod (U.prod (⊤ : Submodule (ZMod p) V₂))
    (W : Set (V₁ × V₂ × V₂)) = paryBentPosSet (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam) ∧
      IsNonDegenerateSubspace (B₁.prod (B₂.prod B₂)) W ∧
      Module.finrank (ZMod p) W =
        Module.finrank (ZMod p) V₁ + Module.finrank (ZMod p) U + Module.finrank (ZMod p) V₂ := by
  dsimp only
  have hB₂_prod_symm : (B₂.prod B₂).IsSymm := by
    refine ⟨fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ↦ ?_⟩
    simp only [LinearMap.BilinForm.prod_apply, hB₂_symm.eq x₁ y₁, hB₂_symm.eq x₂ y₂]
  refine ⟨?_, ?_, ?_⟩
  · rw [pelenGMMF_posSet_eq hp2 hB₂_symm hB₂_nd hf]
    ext ⟨x, y, z⟩
    simp only [SetLike.mem_coe, Submodule.mem_prod, Submodule.mem_top, true_and, and_true,
      Set.mem_ofPred_eq]
    exact Set.ext_iff.mp hU_eq y
  · exact isNonDegenerateSubspace_prod hB₁_symm hB₂_prod_symm
      (isNonDegenerateSubspace_univ hB₁_symm.isRefl hB₁_nd)
      (isNonDegenerateSubspace_prod hB₂_symm hB₂_symm hU_nd
        (isNonDegenerateSubspace_univ hB₂_symm.isRefl hB₂_nd))
  · rw [finrank_submodule_prod, finrank_submodule_prod, finrank_top, finrank_top]
    ring

/-- Submodule structure of $B_-(F)$ for `pelenGMMF`: if $W^-(F) = U$ for a non-degenerate
submodule $U \le V_2$ and $B_1, B_2$ are symmetric nondegenerate, then $B_-(F)$ is the
non-degenerate submodule $\top \times U \times \top$ of dimension $\dim V_1 + \dim U + \dim V_2$. -/
theorem pelenGMMF_negSet_submodule [Fact p.Prime] (hp2 : p ≠ 2)
    [FiniteDimensional (ZMod p) V₁] [FiniteDimensional (ZMod p) V₂]
    {B₁ : LinearMap.BilinForm (ZMod p) V₁} {B₂ : LinearMap.BilinForm (ZMod p) V₂}
    (hB₁_symm : B₁.IsSymm) (hB₁_nd : B₁.Nondegenerate)
    (hB₂_symm : B₂.IsSymm) (hB₂_nd : B₂.Nondegenerate)
    {fFam : V₂ → V₁ → ZMod p} (hf : ∀ z : V₂, IsWeaklyRegularBent B₁ (fFam z))
    {U : Submodule (ZMod p) V₂} (hU_eq : (U : Set V₂) = gmmfNegIndexSet B₁ fFam)
    (hU_nd : IsNonDegenerateSubspace B₂ U) :
    let W : Submodule (ZMod p) (V₁ × V₂ × V₂) :=
      (⊤ : Submodule (ZMod p) V₁).prod (U.prod (⊤ : Submodule (ZMod p) V₂))
    (W : Set (V₁ × V₂ × V₂)) = paryBentNegSet (B₁.prod (B₂.prod B₂)) (pelenGMMF B₂ fFam) ∧
      IsNonDegenerateSubspace (B₁.prod (B₂.prod B₂)) W ∧
      Module.finrank (ZMod p) W =
        Module.finrank (ZMod p) V₁ + Module.finrank (ZMod p) U + Module.finrank (ZMod p) V₂ := by
  dsimp only
  have hB₂_prod_symm : (B₂.prod B₂).IsSymm := by
    refine ⟨fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ↦ ?_⟩
    simp only [LinearMap.BilinForm.prod_apply, hB₂_symm.eq x₁ y₁, hB₂_symm.eq x₂ y₂]
  refine ⟨?_, ?_, ?_⟩
  · rw [pelenGMMF_negSet_eq hp2 hB₂_symm hB₂_nd hf]
    ext ⟨x, y, z⟩
    simp only [SetLike.mem_coe, Submodule.mem_prod, Submodule.mem_top, true_and, and_true,
      Set.mem_ofPred_eq]
    exact Set.ext_iff.mp hU_eq y
  · exact isNonDegenerateSubspace_prod hB₁_symm hB₂_prod_symm
      (isNonDegenerateSubspace_univ hB₁_symm.isRefl hB₁_nd)
      (isNonDegenerateSubspace_prod hB₂_symm hB₂_symm hU_nd
        (isNonDegenerateSubspace_univ hB₂_symm.isRefl hB₂_nd))
  · rw [finrank_submodule_prod, finrank_submodule_prod, finrank_top, finrank_top]
    ring

end PelenGMMF

end Papers.arxiv_2201_07113
