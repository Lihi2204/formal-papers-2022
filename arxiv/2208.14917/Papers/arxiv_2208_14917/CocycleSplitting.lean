module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "Varadhan's Decomposition of Shift-Invariant Closed Uniform Forms
for Large Scale Interacting Systems on General Crystal Lattices", arXiv:2208.14917 (v1),
https://arxiv.org/abs/2208.14917v1. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.Tactic.Linarith

/-!
# Splitting of Real-Valued Additive $2$-Cocycles on Cancellative Commutative Monoids

This module formalizes the algebraic splitting lemma for real-valued additive $2$-cocycles on
cancellative commutative monoids. A binary pairing $H : M \times M \to \mathbb{R}$ satisfying the
additive $2$-cocycle identity
$$H(\alpha, \beta) + H(\alpha + \beta, \gamma) = H(\beta, \gamma) + H(\alpha, \beta + \gamma)$$
splits as a coboundary $H(\alpha, \beta) = h(\alpha) + h(\beta) - h(\alpha + \beta)$ whenever
either:
1. $H$ is symmetric ($H(\alpha, \beta) = H(\beta, \alpha)$) on a cancellative commutative monoid,
   proved by embedding the twisted extension monoid $\mathbb{R} \times_H M$ into its Grothendieck
   group and splitting the inclusion of the divisible abelian group $\mathbb{R}$ via Baer's
   criterion; or
2. $M \cong \mathbb{N}$ or $M \cong \mathbb{Z}$ as additive monoids, proved directly by recursion
   without assuming symmetry.

## Main declarations

- `Papers.arxiv_2208_14917.IsAdditiveTwoCocycle`: the additive $2$-cocycle predicate on a
  commutative monoid with values in $\mathbb{R}$, together with `isAdditiveTwoCocycle_def`,
  `isAdditiveTwoCocycle_iff`, `isAdditiveTwoCocycle_comp_addEquiv`,
  `IsAdditiveTwoCocycle.apply_zero_right`, and `IsAdditiveTwoCocycle.apply_zero_left`.
- `Papers.arxiv_2208_14917.exists_coboundary_of_isSymmetric_cocycle`: every symmetric additive
  $2$-cocycle on a cancellative commutative monoid is a coboundary.
- `Papers.arxiv_2208_14917.exists_coboundary_of_addEquiv_nat`,
  `Papers.arxiv_2208_14917.exists_coboundary_of_addEquiv_int`: every additive $2$-cocycle on an
  additive monoid isomorphic to $\mathbb{N}$ or $\mathbb{Z}$ is a coboundary.
- `Papers.arxiv_2208_14917.exists_coboundary_of_cocycle`: combined splitting theorem matching the
  paper's cocycle splitting lemma.

## Source correspondence

- `\label{lem: splitting1}` (`arXiv:2208.14917v1`, Section 4.2):
  `Papers.arxiv_2208_14917.exists_coboundary_of_cocycle` (with parts (i) and (ii) factored as
  `Papers.arxiv_2208_14917.exists_coboundary_of_isSymmetric_cocycle`,
  `Papers.arxiv_2208_14917.exists_coboundary_of_addEquiv_nat`, and
  `Papers.arxiv_2208_14917.exists_coboundary_of_addEquiv_int`).
-/

@[expose] public section

namespace Papers.arxiv_2208_14917

section CocyclePredicate

variable {M : Type*} [AddCommMonoid M]

/-- A real-valued pairing $H : M \to M \to \mathbb{R}$ on an additive commutative monoid $M$ is an
*additive $2$-cocycle* if it satisfies
$H(\alpha, \beta) + H(\alpha + \beta, \gamma) = H(\beta, \gamma) + H(\alpha, \beta + \gamma)$
for all $\alpha, \beta, \gamma \in M$. -/
def IsAdditiveTwoCocycle (H : M → M → ℝ) : Prop :=
  ∀ α β γ : M, H α β + H (α + β) γ = H β γ + H α (β + γ)

/-- Definitional expansion of `IsAdditiveTwoCocycle`. -/
theorem isAdditiveTwoCocycle_def (H : M → M → ℝ) :
    IsAdditiveTwoCocycle H =
      (∀ α β γ : M, H α β + H (α + β) γ = H β γ + H α (β + γ)) :=
  rfl

@[simp, grind =] theorem isAdditiveTwoCocycle_iff {H : M → M → ℝ} :
    IsAdditiveTwoCocycle H ↔
      ∀ α β γ : M, H α β + H (α + β) γ = H β γ + H α (β + γ) :=
  Iff.rfl

/-- Every coboundary $(\alpha, \beta) \mapsto h(\alpha) + h(\beta) - h(\alpha + \beta)$ is an
additive $2$-cocycle. -/
theorem isAdditiveTwoCocycle_coboundary (h : M → ℝ) :
    IsAdditiveTwoCocycle (fun α β ↦ h α + h β - h (α + β)) := by
  intro α β γ
  dsimp only
  rw [add_assoc]
  linarith

/-- Evaluating an additive $2$-cocycle with $0$ on the right gives $H(\alpha, 0) = H(0, 0)$. -/
theorem IsAdditiveTwoCocycle.apply_zero_right {H : M → M → ℝ} (hH : IsAdditiveTwoCocycle H)
    (α : M) : H α 0 = H 0 0 := by
  have h := hH α 0 0
  simp only [add_zero] at h
  linarith

/-- Evaluating an additive $2$-cocycle with $0$ on the left gives $H(0, \beta) = H(0, 0)$. -/
theorem IsAdditiveTwoCocycle.apply_zero_left {H : M → M → ℝ} (hH : IsAdditiveTwoCocycle H)
    (β : M) : H 0 β = H 0 0 := by
  have h := hH 0 0 β
  simp only [zero_add] at h
  linarith

/-- Transfer of the additive $2$-cocycle predicate along an additive monoid equivalence. -/
theorem isAdditiveTwoCocycle_comp_addEquiv {N : Type*} [AddCommMonoid N]
    (e : M ≃+ N) {H : N → N → ℝ} :
    IsAdditiveTwoCocycle (fun α β ↦ H (e α) (e β)) ↔ IsAdditiveTwoCocycle H := by
  constructor
  · intro hH x y z
    have h := hH (e.symm x) (e.symm y) (e.symm z)
    simpa only [map_add, AddEquiv.apply_symm_apply] using h
  · intro hH α β γ
    simpa only [map_add] using hH (e α) (e β) (e γ)

end CocyclePredicate

section SymmetricSplitting

private structure TwistedMonoid {M : Type*} (H : M → M → ℝ) where
  fst : ℝ
  snd : M

private theorem TwistedMonoid.ext {M : Type*} {H : M → M → ℝ} {x y : TwistedMonoid H}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x
  cases y
  simp_all

@[instance_reducible]
private def twistedAddCancelCommMonoid {M : Type*} [AddCancelCommMonoid M]
    {H : M → M → ℝ} (hH : IsAdditiveTwoCocycle H) (hsym : ∀ α β, H α β = H β α) :
    AddCancelCommMonoid (TwistedMonoid H) :=
  let _ : Zero (TwistedMonoid H) := ⟨⟨0, 0⟩⟩
  let _ : Add (TwistedMonoid H) :=
    ⟨fun x y ↦ ⟨x.fst + y.fst + (H x.snd y.snd - H 0 0), x.snd + y.snd⟩⟩
  { zero_add := fun x ↦ TwistedMonoid.ext
      (by
        change 0 + x.fst + (H 0 x.snd - H 0 0) = x.fst
        rw [hH.apply_zero_left x.snd]
        linarith)
      (zero_add x.snd)
    add_zero := fun x ↦ TwistedMonoid.ext
      (by
        change x.fst + 0 + (H x.snd 0 - H 0 0) = x.fst
        rw [hH.apply_zero_right x.snd]
        linarith)
      (add_zero x.snd)
    nsmul := nsmulRec
    add_comm := fun x y ↦ TwistedMonoid.ext
      (by
        change x.fst + y.fst + (H x.snd y.snd - H 0 0) =
          y.fst + x.fst + (H y.snd x.snd - H 0 0)
        rw [hsym x.snd y.snd]
        linarith)
      (add_comm _ _)
    add_assoc := fun x y z ↦ TwistedMonoid.ext
      (by
        change x.fst + y.fst + (H x.snd y.snd - H 0 0) + z.fst +
            (H (x.snd + y.snd) z.snd - H 0 0) =
          x.fst + (y.fst + z.fst + (H y.snd z.snd - H 0 0)) +
            (H x.snd (y.snd + z.snd) - H 0 0)
        have := hH x.snd y.snd z.snd
        linarith)
      (add_assoc _ _ _)
    add_left_cancel := fun x y z h ↦ by
      have hfst : x.fst + y.fst + (H x.snd y.snd - H 0 0) =
          x.fst + z.fst + (H x.snd z.snd - H 0 0) := congrArg TwistedMonoid.fst h
      have hsnd : x.snd + y.snd = x.snd + z.snd := congrArg TwistedMonoid.snd h
      have hyz : y.snd = z.snd := add_left_cancel hsnd
      refine TwistedMonoid.ext ?_ hyz
      rw [hyz] at hfst
      linarith }

/-- Every symmetric real-valued additive $2$-cocycle on a cancellative commutative monoid $M$
splits as a coboundary $H(\alpha, \beta) = h(\alpha) + h(\beta) - h(\alpha + \beta)$. -/
theorem exists_coboundary_of_isSymmetric_cocycle {M : Type*} [AddCancelCommMonoid M]
    {H : M → M → ℝ} (hH : IsAdditiveTwoCocycle H) (hsym : ∀ α β, H α β = H β α) :
    ∃ h : M → ℝ, ∀ α β : M, H α β = h α + h β - h (α + β) := by
  let _ : AddCancelCommMonoid (TwistedMonoid H) := twistedAddCancelCommMonoid hH hsym
  let inl : ℝ →+ TwistedMonoid H :=
    { toFun := fun r ↦ ⟨r, 0⟩
      map_zero' := rfl
      map_add' := fun r s ↦ TwistedMonoid.ext (by change r + s = r + s + (H 0 0 - H 0 0); linarith)
        (by change (0 : M) = 0 + 0; simp) }
  have hinl_inj : Function.Injective inl := fun r s h ↦ congrArg TwistedMonoid.fst h
  let ι : ℝ →+ Algebra.GrothendieckAddGroup (TwistedMonoid H) :=
    Algebra.GrothendieckAddGroup.of.comp inl
  have hι_inj : Function.Injective ι :=
    Algebra.GrothendieckAddGroup.of_injective.comp hinl_inj
  obtain ⟨ρ, hρ⟩ := (Module.Baer.of_divisible ℝ).extension_property
    ι.toIntLinearMap hι_inj LinearMap.id
  refine ⟨fun α ↦ ρ (Algebra.GrothendieckAddGroup.of ⟨0, α⟩) + H 0 0, fun α β ↦ ?_⟩
  have hrel : (⟨0, α⟩ : TwistedMonoid H) + ⟨0, β⟩ =
      inl (H α β - H 0 0) + ⟨0, α + β⟩ := by
    refine TwistedMonoid.ext ?_ ?_
    · change 0 + 0 + (H α β - H 0 0) = (H α β - H 0 0) + 0 + (H 0 (α + β) - H 0 0)
      rw [hH.apply_zero_left (α + β)]
      linarith
    · change α + β = 0 + (α + β)
      simp
  have hmap := congrArg (fun x ↦ ρ (Algebra.GrothendieckAddGroup.of x)) hrel
  have hρ_inl : ρ (Algebra.GrothendieckAddGroup.of (inl (H α β - H 0 0))) = H α β - H 0 0 :=
    LinearMap.congr_fun hρ (H α β - H 0 0)
  simp only [map_add, hρ_inl] at hmap
  linarith

end SymmetricSplitting

section NatAndIntSplitting

private def cocyclePrimitiveNat (H : ℕ → ℕ → ℝ) : ℕ → ℝ
  | 0 => H 0 0
  | n + 1 => cocyclePrimitiveNat H n - H n 1

private theorem exists_coboundary_nat {H : ℕ → ℕ → ℝ} (hH : IsAdditiveTwoCocycle H) :
    ∃ h : ℕ → ℝ, ∀ m n : ℕ, H m n = h m + h n - h (m + n) := by
  refine ⟨cocyclePrimitiveNat H, fun m n ↦ ?_⟩
  induction n generalizing m with
  | zero =>
    rw [hH.apply_zero_right m, add_zero]
    simp [cocyclePrimitiveNat]
  | succ n ih =>
    have hcoc := hH m n 1
    have hmn := ih m
    have hstep₁ : cocyclePrimitiveNat H (n + 1) = cocyclePrimitiveNat H n - H n 1 := rfl
    have hstep₂ : cocyclePrimitiveNat H (m + n + 1) =
        cocyclePrimitiveNat H (m + n) - H (m + n) 1 := rfl
    rw [← add_assoc m n 1]
    linarith

private def cocyclePrimitiveIntPos (H : ℤ → ℤ → ℝ) : ℕ → ℝ
  | 0 => H 0 0
  | n + 1 => cocyclePrimitiveIntPos H n - H n 1

private def cocyclePrimitiveIntNeg (H : ℤ → ℤ → ℝ) : ℕ → ℝ
  | 0 => H 0 0
  | n + 1 => cocyclePrimitiveIntNeg H n + H (-(n + 1 : ℤ)) 1

private def cocyclePrimitiveInt (H : ℤ → ℤ → ℝ) : ℤ → ℝ
  | Int.ofNat n => cocyclePrimitiveIntPos H n
  | Int.negSucc n => cocyclePrimitiveIntNeg H (n + 1)

private theorem cocyclePrimitiveInt_add_one (H : ℤ → ℤ → ℝ) (a : ℤ) :
    cocyclePrimitiveInt H (a + 1) = cocyclePrimitiveInt H a - H a 1 := by
  cases a with
  | ofNat n =>
    change cocyclePrimitiveIntPos H (n + 1) = cocyclePrimitiveIntPos H n - H n 1
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      have h0 : Int.negSucc 0 + 1 = Int.ofNat 0 := rfl
      rw [h0]
      change cocyclePrimitiveIntPos H 0 =
        cocyclePrimitiveIntNeg H 1 - H (Int.negSucc 0) 1
      change H 0 0 = (H 0 0 + H (-(0 + 1 : ℤ)) 1) - H (-1) 1
      norm_num
    | succ n =>
      have hsucc : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      have hneg : Int.negSucc (n + 1) = -((n + 1 : ℕ) + 1 : ℤ) := by omega
      rw [hsucc]
      change cocyclePrimitiveIntNeg H (n + 1) =
        cocyclePrimitiveIntNeg H (n + 2) - H (Int.negSucc (n + 1)) 1
      rw [hneg]
      change cocyclePrimitiveIntNeg H (n + 1) =
        (cocyclePrimitiveIntNeg H (n + 1) + H (-((n + 1 : ℕ) + 1 : ℤ)) 1) -
          H (-((n + 1 : ℕ) + 1 : ℤ)) 1
      linarith

private theorem exists_coboundary_int {H : ℤ → ℤ → ℝ} (hH : IsAdditiveTwoCocycle H) :
    ∃ h : ℤ → ℝ, ∀ a b : ℤ, H a b = h a + h b - h (a + b) := by
  refine ⟨cocyclePrimitiveInt H, fun a b ↦ ?_⟩
  induction b using Int.induction_on generalizing a with
  | zero =>
    rw [hH.apply_zero_right a, add_zero]
    change H 0 0 = cocyclePrimitiveInt H a + cocyclePrimitiveIntPos H 0 - cocyclePrimitiveInt H a
    simp [cocyclePrimitiveIntPos]
  | succ n ih =>
    have hcoc := hH a (n : ℤ) 1
    have hih := ih a
    have hstep₁ := cocyclePrimitiveInt_add_one H (n : ℤ)
    have hstep₂ := cocyclePrimitiveInt_add_one H (a + (n : ℤ))
    rw [← add_assoc a (n : ℤ) 1]
    linarith
  | pred n ih =>
    have hcoc := hH a (-(n : ℤ) - 1) 1
    have hih := ih a
    have hstep₁ := cocyclePrimitiveInt_add_one H (-(n : ℤ) - 1)
    have hstep₂ := cocyclePrimitiveInt_add_one H (a + (-(n : ℤ) - 1))
    have h1 : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by omega
    have h2 : a + (-(n : ℤ) - 1) + 1 = a + -(n : ℤ) := by omega
    rw [h1] at hcoc hstep₁
    rw [h2] at hstep₂
    linarith

/-- Every real-valued additive $2$-cocycle on an additive commutative monoid isomorphic to
$\mathbb{N}$ splits as a coboundary (without assuming symmetry). -/
theorem exists_coboundary_of_addEquiv_nat {M : Type*} [AddCommMonoid M]
    {H : M → M → ℝ} (hH : IsAdditiveTwoCocycle H) (hM : Nonempty (M ≃+ ℕ)) :
    ∃ h : M → ℝ, ∀ α β : M, H α β = h α + h β - h (α + β) := by
  obtain ⟨e⟩ := hM
  have hH' : IsAdditiveTwoCocycle (fun m n : ℕ ↦ H (e.symm m) (e.symm n)) :=
    (isAdditiveTwoCocycle_comp_addEquiv e.symm).mpr hH
  obtain ⟨h', hh'⟩ := exists_coboundary_nat hH'
  refine ⟨fun α ↦ h' (e α), fun α β ↦ ?_⟩
  have h := hh' (e α) (e β)
  simpa only [AddEquiv.symm_apply_apply, map_add] using h

/-- Every real-valued additive $2$-cocycle on an additive commutative monoid isomorphic to
$\mathbb{Z}$ splits as a coboundary (without assuming symmetry). -/
theorem exists_coboundary_of_addEquiv_int {M : Type*} [AddCommMonoid M]
    {H : M → M → ℝ} (hH : IsAdditiveTwoCocycle H) (hM : Nonempty (M ≃+ ℤ)) :
    ∃ h : M → ℝ, ∀ α β : M, H α β = h α + h β - h (α + β) := by
  obtain ⟨e⟩ := hM
  have hH' : IsAdditiveTwoCocycle (fun a b : ℤ ↦ H (e.symm a) (e.symm b)) :=
    (isAdditiveTwoCocycle_comp_addEquiv e.symm).mpr hH
  obtain ⟨h', hh'⟩ := exists_coboundary_int hH'
  refine ⟨fun α ↦ h' (e α), fun α β ↦ ?_⟩
  have h := hh' (e α) (e β)
  simpa only [AddEquiv.symm_apply_apply, map_add] using h

end NatAndIntSplitting

section CombinedSplitting

/-- Let $M$ be a cancellative additive commutative monoid and $H : M \times M \to \mathbb{R}$ an
additive $2$-cocycle. If either $H$ is symmetric, or $M \cong \mathbb{N}$ or $M \cong \mathbb{Z}$
as additive commutative monoids, then there exists $h : M \to \mathbb{R}$ such that
$H(\alpha, \beta) = h(\alpha) + h(\beta) - h(\alpha + \beta)$ for all $\alpha, \beta \in M$. -/
theorem exists_coboundary_of_cocycle {M : Type*} [AddCancelCommMonoid M]
    {H : M → M → ℝ} (hH : IsAdditiveTwoCocycle H)
    (hcond : (∀ α β : M, H α β = H β α) ∨ Nonempty (M ≃+ ℕ) ∨ Nonempty (M ≃+ ℤ)) :
    ∃ h : M → ℝ, ∀ α β : M, H α β = h α + h β - h (α + β) := by
  rcases hcond with hsym | hnat | hint
  · exact exists_coboundary_of_isSymmetric_cocycle hH hsym
  · exact exists_coboundary_of_addEquiv_nat hH hnat
  · exact exists_coboundary_of_addEquiv_int hH hint

end CombinedSplitting

end Papers.arxiv_2208_14917
