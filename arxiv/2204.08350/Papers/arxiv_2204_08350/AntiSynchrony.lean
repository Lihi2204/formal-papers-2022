module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eddie Nijholt, Lee DeVille, "Dynamical
   systems defined on simplicial complexes: symmetries, conjugacies, and invariant subspaces",
   arXiv:2204.08350, https://arxiv.org/abs/2204.08350, DOI: https://doi.org/10.1063/5.0093842.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08350.Colorings

/-!
# Anti-Synchrony Subspaces and Classification of Invariant Simplicial Subspaces

Formalization of the second part of Section 7 ("Invariant spaces", ) of
Nijholt and DeVille, *Dynamical systems defined on simplicial complexes: symmetries, conjugacies,
and invariant subspaces* (`arXiv:2204.08350v1`), verified under standard Lean axioms:

## Source correspondence

- **Anti-synchrony subspaces and converse coordinate realization** (,
  Remark 7.6): `antiSynchronySubspace`, `coordAntiSynchronySubspace`,
  `exists_antiColoring_eq_coordAntiSynchronySubspace`, `colorAntiSynchronySubmodule`,
  `isUpBalanced_iff_mem_colorAntiSynchronySubmodule`,
  `isUpBalanced_iff_forall_inducedUpColoring`,
  `isDownBalanced_iff_mem_colorAntiSynchronySubmodule`, and
  `isDownBalanced_iff_forall_inducedDownColoring`.
- **Main classification theorem** (Theorem 7.7, ):
  `antiSynchronySubspace_upCoupling_invariant_iff` and
  `antiSynchronySubspace_downCoupling_invariant_iff`, together with smooth (`ContDiff ℝ (∞ : ℕ∞)`)
  and general `ContDiff ℝ n` (`n : WithTop ℕ∞`) strengthenings.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_08350

open AbstractSimplicialComplex
open scoped ContDiff InnerProductSpace

universe u

/-! ### 1. Anti-synchrony subspaces, converse realization, and algorithmic balance criteria -/

section AntiSynchronySubspaces

variable {ι : Type u}

/-- Anti-synchrony subspace `Δ_{K_d} ≤ K.HilbertChain d` associated to a `d`-cell coloring `c`,
cut out by `x_s = x_t` when `c s = c t` and `x_s = -x_t` when `c s = -c t`. -/
def antiSynchronySubspace {κ : Type*} (K : AbstractSimplicialComplex ι) (d : ℕ)
    (c : K.RealizationCell d → (κ →₀ ℤ)) : Submodule ℝ (K.HilbertChain d) where
  carrier := {x : K.HilbertChain d |
    (∀ s t, c s = c t → x s = x t) ∧ (∀ s t, c s = -c t → x s = -x t)}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩
  add_mem' {x y} hx hy :=
    ⟨fun s t hst ↦ by simp [hx.1 s t hst, hy.1 s t hst],
      fun s t hst ↦ by simp [hx.2 s t hst, hy.2 s t hst]; ring⟩
  smul_mem' r {x} hx :=
    ⟨fun s t hst ↦ by simp [hx.1 s t hst], fun s t hst ↦ by simp [hx.2 s t hst]⟩

/-- Carrier unfolding of `antiSynchronySubspace`. -/
theorem antiSynchronySubspace_carrier {κ : Type*} (K : AbstractSimplicialComplex ι) (d : ℕ)
    (c : K.RealizationCell d → (κ →₀ ℤ)) :
    (antiSynchronySubspace K d c : Set (K.HilbertChain d)) =
      {x : K.HilbertChain d |
        (∀ s t, c s = c t → x s = x t) ∧ (∀ s t, c s = -c t → x s = -x t)} := by rfl

/-- Membership characterization for `antiSynchronySubspace`. -/
@[simp, grind =] theorem mem_antiSynchronySubspace_iff {κ : Type*}
    {K : AbstractSimplicialComplex ι} {d : ℕ} {c : K.RealizationCell d → (κ →₀ ℤ)}
    {x : K.HilbertChain d} :
    x ∈ antiSynchronySubspace K d c ↔
      (∀ s t, c s = c t → x s = x t) ∧ (∀ s t, c s = -c t → x s = -x t) := by rfl

/-- If `c s = 0` and `x ∈ antiSynchronySubspace K d c`, then `x s = 0`. -/
theorem apply_eq_zero_of_mem_antiSynchronySubspace {κ : Type*}
    {K : AbstractSimplicialComplex ι} {d : ℕ} {c : K.RealizationCell d → (κ →₀ ℤ)}
    {x : K.HilbertChain d} (hx : x ∈ antiSynchronySubspace K d c)
    {s : K.RealizationCell d} (hs : c s = 0) : x s = 0 := by
  have hneg : x s = -x s := hx.2 s s (by rw [hs, neg_zero]); linarith

/-- Subspace of `K.HilbertChain d` cut out by an arbitrary collection of coordinate equations of
the form `x_s = x_t` (`eqRel s t`), `x_s = -x_t` (`antiRel s t`), and `x_s = 0`
(`s ∈ zeroSet`). -/
def coordAntiSynchronySubspace (K : AbstractSimplicialComplex ι) (d : ℕ)
    (eqRel antiRel : K.RealizationCell d → K.RealizationCell d → Prop)
    (zeroSet : Set (K.RealizationCell d)) : Submodule ℝ (K.HilbertChain d) where
  carrier := {x : K.HilbertChain d |
    (∀ s t, eqRel s t → x s = x t) ∧ (∀ s t, antiRel s t → x s = -x t) ∧
      (∀ s ∈ zeroSet, x s = 0)}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ _ ↦ rfl⟩
  add_mem' {x y} hx hy :=
    ⟨fun s t h ↦ by simp [hx.1 s t h, hy.1 s t h],
      fun s t h ↦ by simp [hx.2.1 s t h, hy.2.1 s t h]; ring,
      fun s h ↦ by simp [hx.2.2 s h, hy.2.2 s h]⟩
  smul_mem' r {x} hx :=
    ⟨fun s t h ↦ by simp [hx.1 s t h], fun s t h ↦ by simp [hx.2.1 s t h],
      fun s h ↦ by simp [hx.2.2 s h]⟩

/-- Membership characterization for `coordAntiSynchronySubspace`. -/
@[simp, grind =] theorem mem_coordAntiSynchronySubspace_iff
    {K : AbstractSimplicialComplex ι} {d : ℕ}
    {eqRel antiRel : K.RealizationCell d → K.RealizationCell d → Prop}
    {zeroSet : Set (K.RealizationCell d)} {x : K.HilbertChain d} :
    x ∈ coordAntiSynchronySubspace K d eqRel antiRel zeroSet ↔
      (∀ s t, eqRel s t → x s = x t) ∧
      (∀ s t, antiRel s t → x s = -x t) ∧
      (∀ s ∈ zeroSet, x s = 0) := by rfl

/-- Every subspace of `K.HilbertChain d` cut out by coordinate equations of the form `x_s = x_t`,
`x_s = -x_t`, and `x_s = 0` equals `antiSynchronySubspace K d c` for a finite color type `κ` and
an anti-coloring `c`. -/
theorem exists_antiColoring_eq_coordAntiSynchronySubspace (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (d : ℕ)
    (eqRel antiRel : K.RealizationCell d → K.RealizationCell d → Prop)
    (zeroSet : Set (K.RealizationCell d)) :
    ∃ (κ : Type u) (_ : Fintype κ) (c : K.RealizationCell d → (κ →₀ ℤ)),
      IsAntiColoring K d c ∧
        coordAntiSynchronySubspace K d eqRel antiRel zeroSet = antiSynchronySubspace K d c := by
  classical
  let W := coordAntiSynchronySubspace K d eqRel antiRel zeroSet
  let S := {s : K.RealizationCell d // ¬ ∀ y ∈ W, y s = 0}
  let rel : Setoid S :=
    { r := fun s t ↦ (∀ y ∈ W, y s.1 = y t.1) ∨ (∀ y ∈ W, y s.1 = -y t.1)
      iseqv :=
        { refl := fun _ ↦ Or.inl fun _ _ ↦ rfl
          symm := fun h ↦ h.elim (fun h1 ↦ Or.inl fun y hy ↦ (h1 y hy).symm)
            (fun h2 ↦ Or.inr fun y hy ↦ by linarith [h2 y hy])
          trans := fun h1 h2 ↦ by
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact Or.inl fun y hy ↦ (h1 y hy).trans (h2 y hy)
            · exact Or.inr fun y hy ↦ (h1 y hy).trans (h2 y hy)
            · exact Or.inr fun y hy ↦ by linarith [h1 y hy, h2 y hy]
            · exact Or.inl fun y hy ↦ by linarith [h1 y hy, h2 y hy] } }
  let κ := Quotient rel
  let fκ : Fintype κ := Fintype.ofFinite κ
  let sgn : S → ℤ := fun s ↦ if ∀ y ∈ W, y s.1 = y (⟦s⟧ : κ).out.1 then 1 else -1
  let c : K.RealizationCell d → (κ →₀ ℤ) := fun s ↦
    if hs : ∀ y ∈ W, y s = 0 then 0 else sgn ⟨s, hs⟩ • Finsupp.single (⟦⟨s, hs⟩⟧ : κ) 1
  have hc_pos : ∀ s, (∀ y ∈ W, y s = 0) → c s = 0 := fun s hz ↦ by
    dsimp only [c]; split_ifs with hs
    · rfl
    · exact False.elim (hs hz)
  have hc_neg : ∀ (s : K.RealizationCell d) (hs : ¬ ∀ y ∈ W, y s = 0),
      c s = sgn ⟨s, hs⟩ • Finsupp.single (⟦⟨s, hs⟩⟧ : κ) 1 := fun s hs ↦ by
    dsimp only [c]; split_ifs with h
    · exact False.elim (hs h)
    · rfl
  have hsgn_cases : ∀ s : S, sgn s = 1 ∨ sgn s = -1 := fun s ↦ by
    dsimp only [sgn]; split_ifs <;> simp
  have hsgn_ne : ∀ s : S, sgn s ≠ 0 := fun s ↦ by rcases hsgn_cases s with h | h <;> omega
  have hc : IsAntiColoring K d c := isAntiColoring_iff.mpr fun s ↦ by
    by_cases hs : ∀ y ∈ W, y s = 0
    · rw [hc_pos s hs]; exact zero_mem_colorBasis
    · rw [hc_neg s hs]
      rcases hsgn_cases ⟨s, hs⟩ with h1 | h1 <;> rw [h1] <;> simp
  have hsgn_spec : ∀ (s : S) (y : K.HilbertChain d), y ∈ W →
      y s.1 = (sgn s : ℝ) * y (⟦s⟧ : κ).out.1 := fun s y hy ↦ by
    have heither : (∀ z ∈ W, z s.1 = z (⟦s⟧ : κ).out.1) ∨
        (∀ z ∈ W, z s.1 = -z (⟦s⟧ : κ).out.1) :=
      Quotient.exact (Quotient.out_eq (⟦s⟧ : κ)).symm
    dsimp only [sgn]; split_ifs with hpos
    · simp [hpos y hy]
    · simp [(heither.resolve_left hpos) y hy]
  have hc_zero_iff : ∀ s, c s = 0 ↔ ∀ y ∈ W, y s = 0 := fun s ↦ by
    refine ⟨fun h0 ↦ ?_, hc_pos s⟩
    by_contra hs
    have hk := DFunLike.congr_fun ((hc_neg s hs).symm.trans h0) (⟦⟨s, hs⟩⟧ : κ)
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one,
      Finsupp.coe_zero, Pi.zero_apply] at hk
    exact hsgn_ne ⟨s, hs⟩ hk
  have hc_rel : ∀ (s t : K.RealizationCell d) (ε : ℤ), (ε = 1 ∨ ε = -1) →
      (c s = ε • c t ↔ ∀ y ∈ W, y s = (ε : ℝ) * y t) := by
    intro s t ε hε
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> decide
    by_cases hs : ∀ y ∈ W, y s = 0
    · have hcs : c s = 0 := (hc_zero_iff s).mpr hs
      rw [hcs, eq_comm, smul_eq_zero, or_iff_right hε0, hc_zero_iff]
      refine ⟨fun ht y hy ↦ by simp [hs y hy, ht y hy], fun h y hy ↦ ?_⟩
      have hyt := (hs y hy).symm.trans (h y hy)
      rcases hε with rfl | rfl <;> simp at hyt <;> linarith
    · refine ⟨fun hst y hy ↦ ?_, fun hwy ↦ ?_⟩
      · have ht : ¬ ∀ z ∈ W, z t = 0 := fun ht0 ↦
          hs ((hc_zero_iff s).mp (by rw [hst, (hc_zero_iff t).mpr ht0, smul_zero]))
        let s' : S := ⟨s, hs⟩; let t' : S := ⟨t, ht⟩
        have hst' : sgn s' • Finsupp.single (⟦s'⟧ : κ) (1 : ℤ) =
            (ε * sgn t') • Finsupp.single (⟦t'⟧ : κ) (1 : ℤ) := by
          have h1 := hst
          rw [hc_neg s hs, hc_neg t ht, smul_smul] at h1
          exact h1
        have hk : (⟦s'⟧ : κ) = ⟦t'⟧ := by
          by_contra hne
          have hev := DFunLike.congr_fun hst' (⟦s'⟧ : κ)
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same,
            mul_one, Finsupp.single_eq_of_ne hne, mul_zero] at hev
          exact hsgn_ne s' hev
        have hsgn_eq : sgn s' = ε * sgn t' := by
          have hev := DFunLike.congr_fun hst' (⟦s'⟧ : κ)
          rw [← hk] at hev; simpa using hev
        rw [hsgn_spec s' y hy, hsgn_spec t' y hy, ← hk, hsgn_eq]; push_cast; ring
      · have ht : ¬ ∀ z ∈ W, z t = 0 := fun ht0 ↦
          hs fun y hy ↦ by rw [hwy y hy, ht0 y hy, mul_zero]
        let s' : S := ⟨s, hs⟩; let t' : S := ⟨t, ht⟩
        have hk : (⟦s'⟧ : κ) = ⟦t'⟧ := Quotient.sound <| by
          rcases hε with rfl | rfl
          · exact Or.inl fun y hy ↦ by simpa using hwy y hy
          · exact Or.inr fun y hy ↦ by simpa using hwy y hy
        have hsgn_eq : sgn s' = ε * sgn t' := by
          by_contra hne
          have hsum : (sgn s' : ℝ) = -(ε : ℝ) * (sgn t' : ℝ) := by
            rcases hsgn_cases s' with h1 | h1 <;> rcases hsgn_cases t' with h2 | h2 <;>
              rcases hε with rfl | rfl <;> simp_all
          exact hs fun y hy ↦ by
            have hout : y (⟦t'⟧ : κ).out.1 = y (⟦s'⟧ : κ).out.1 :=
              congrArg (fun q : κ ↦ y q.out.1) hk.symm
            have h1 : y s = (sgn s' : ℝ) * y (⟦s'⟧ : κ).out.1 := hsgn_spec s' y hy
            have h2 : y t = (sgn t' : ℝ) * y (⟦s'⟧ : κ).out.1 :=
              (hsgn_spec t' y hy).trans (by rw [hout])
            have h3 : y s = (ε : ℝ) * y t := hwy y hy
            have h4 : y s = -y s := by
              calc y s = (ε : ℝ) * ((sgn t' : ℝ) * y (⟦s'⟧ : κ).out.1) := by rw [h3, h2]
                _ = -((sgn s' : ℝ) * y (⟦s'⟧ : κ).out.1) := by rw [hsum]; ring
                _ = -y s := by rw [h1]
            linarith
        rw [hc_neg s hs, hc_neg t ht, smul_smul]
        change sgn s' • Finsupp.single (⟦s'⟧ : κ) 1 = (ε * sgn t') • Finsupp.single (⟦t'⟧ : κ) 1
        rw [hk, hsgn_eq]
  refine ⟨κ, fκ, c, hc, Submodule.ext fun x ↦ ?_⟩
  rw [mem_coordAntiSynchronySubspace_iff, mem_antiSynchronySubspace_iff]
  refine ⟨fun hx ↦ ⟨fun s t hst ↦ ?_, fun s t hst ↦ ?_⟩,
    fun ⟨heq, hanti⟩ ↦ ⟨fun s t h ↦ heq s t ?_, fun s t h ↦ hanti s t ?_, fun s hs0 ↦ ?_⟩⟩
  · simpa using (hc_rel s t 1 (Or.inl rfl)).mp (by simpa using hst) x hx
  · simpa using (hc_rel s t (-1) (Or.inr rfl)).mp (by simpa using hst) x hx
  · simpa using (hc_rel s t 1 (Or.inl rfl)).mpr fun y hy ↦ by simpa using hy.1 s t h
  · simpa using (hc_rel s t (-1) (Or.inr rfl)).mpr fun y hy ↦ by simpa using hy.2.1 s t h
  · exact apply_eq_zero_of_mem_antiSynchronySubspace ⟨heq, hanti⟩
      ((hc_zero_iff s).mpr fun y hy ↦ hy.2.2 s hs0)

/-- Color-module anti-synchrony submodule `Δ_{K_d}^𝒦 ≤ (K.RealizationCell d → (κ →₀ ℤ))`
cut out by the same equality and anti-equality constraints as `antiSynchronySubspace`. -/
def colorAntiSynchronySubmodule {κ : Type*} (K : AbstractSimplicialComplex ι) (d : ℕ)
    (c : K.RealizationCell d → (κ →₀ ℤ)) :
    Submodule ℤ (K.RealizationCell d → (κ →₀ ℤ)) where
  carrier := {z : K.RealizationCell d → (κ →₀ ℤ) |
    (∀ s t, c s = c t → z s = z t) ∧ (∀ s t, c s = -c t → z s = -z t)}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩
  add_mem' {x y} hx hy :=
    ⟨fun s t hst ↦ by simp [hx.1 s t hst, hy.1 s t hst],
      fun s t hst ↦ by simp [hx.2 s t hst, hy.2 s t hst]; abel⟩
  smul_mem' r {x} hx :=
    ⟨fun s t hst ↦ by simp [hx.1 s t hst], fun s t hst ↦ by simp [hx.2 s t hst]⟩

/-- Membership characterization for `colorAntiSynchronySubmodule`. -/
@[simp, grind =] theorem mem_colorAntiSynchronySubmodule_iff {κ : Type*}
    {K : AbstractSimplicialComplex ι} {d : ℕ} {c : K.RealizationCell d → (κ →₀ ℤ)}
    {z : K.RealizationCell d → (κ →₀ ℤ)} :
    z ∈ colorAntiSynchronySubmodule K d c ↔
      (∀ s t, c s = c t → z s = z t) ∧ (∀ s t, c s = -c t → z s = -z t) := by rfl

section AlgorithmicBalanceCriteria

variable [LinearOrder ι] (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
  {κ : Type*}

private theorem zsmul_finsupp_inj {m n : ℤ} {a : κ →₀ ℤ} (ha : a ≠ 0) (h : m • a = n • a) :
    m = n := by
  classical
  obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr ha
  exact mul_right_cancel₀ (Finsupp.mem_support_iff.mp hk)
    (by simpa using DFunLike.congr_fun h k)

/-- Algorithmic criterion for `IsUpBalanced`: `c` is up-balanced with respect to `cP` iff
`B_{d + 1}([K̄_d^↑]_{a, P}) ∈ Δ_{K_d}^𝒦` for all `P ∈ cP` and `a : κ →₀ ℤ`. -/
theorem isUpBalanced_iff_mem_colorAntiSynchronySubmodule (d : ℕ)
    (cP : Set (Set (K.RealizationCell (d + 1)))) (c : K.RealizationCell d → (κ →₀ ℤ)) :
    IsUpBalanced K d cP c ↔
      ∀ P ∈ cP, ∀ a : κ →₀ ℤ,
        colorBoundaryUp K d (filteredUpColoring K d c a P) ∈
          colorAntiSynchronySubmodule K d c := by
  rw [isUpBalanced_iff]
  refine ⟨fun ⟨heq, hanti⟩ P hP a ↦ ⟨fun e f hef ↦ ?_, fun e f hef ↦ ?_⟩,
    fun h ↦ ⟨fun e f hef P hP a ↦ ?_, fun e f hef P hP a ↦ ?_⟩⟩
  · rw [colorBoundaryUp_filteredUpColoring, colorBoundaryUp_filteredUpColoring,
      heq e f hef P hP a]
  · rw [colorBoundaryUp_filteredUpColoring, colorBoundaryUp_filteredUpColoring,
      hanti e f hef P hP a, neg_smul]
  · by_cases ha : a = 0
    · subst ha; simp
    · have hm := (h P hP a).1 e f hef
      rw [colorBoundaryUp_filteredUpColoring, colorBoundaryUp_filteredUpColoring] at hm
      exact zsmul_finsupp_inj ha hm
  · by_cases ha : a = 0
    · subst ha; simp
    · have hm := (h P hP a).2 e f hef
      rw [colorBoundaryUp_filteredUpColoring, colorBoundaryUp_filteredUpColoring, ← neg_smul] at hm
      exact zsmul_finsupp_inj ha hm

/-- Finite-range algorithmic criterion for `IsUpBalanced`: it suffices to test
`a = inducedUpColoring K d c t` as `t` ranges over `K.RealizationCell (d + 1)`. -/
theorem isUpBalanced_iff_forall_inducedUpColoring (d : ℕ)
    (cP : Set (Set (K.RealizationCell (d + 1)))) (c : K.RealizationCell d → (κ →₀ ℤ)) :
    IsUpBalanced K d cP c ↔
      ∀ P ∈ cP, ∀ t : K.RealizationCell (d + 1),
        colorBoundaryUp K d (filteredUpColoring K d c (inducedUpColoring K d c t) P) ∈
          colorAntiSynchronySubmodule K d c := by
  classical
  rw [isUpBalanced_iff_mem_colorAntiSynchronySubmodule]
  refine ⟨fun h P hP t ↦ h P hP _, fun h P hP a ↦ ?_⟩
  by_cases ha : ∃ t : K.RealizationCell (d + 1),
      inducedUpColoring K d c t = a ∨ inducedUpColoring K d c t = -a
  · rcases ha with ⟨t, rfl | ht⟩
    · exact h P hP t
    · have heq : filteredUpColoring K d c a P =
          filteredUpColoring K d c (inducedUpColoring K d c t) P := funext fun s ↦ by
        rw [filteredUpColoring_apply, filteredUpColoring_apply]
        refine if_congr ?_ rfl rfl
        rw [ht, neg_neg, or_comm]
      rw [heq]; exact h P hP t
  · push Not at ha
    have hzero : filteredUpColoring K d c a P = 0 := funext fun s ↦ by
      rw [filteredUpColoring_apply, Pi.zero_apply]
      split_ifs with hs
      · exact False.elim (hs.2.elim (ha s).1 (ha s).2)
      · rfl
    rw [hzero, map_zero]; exact Submodule.zero_mem _

/-- Algorithmic criterion for `IsDownBalanced`: `c` is down-balanced with respect to `cQ` iff
`B_d^T([K̄_d^↓]_{a, Q}) ∈ Δ_{K_d}^𝒦` for all `Q ∈ cQ` and `a : κ →₀ ℤ`. -/
theorem isDownBalanced_iff_mem_colorAntiSynchronySubmodule (d : ℕ)
    (cQ : Set (Set (K.OrderedPrevCell d))) (c : K.RealizationCell d → (κ →₀ ℤ)) :
    IsDownBalanced K d cQ c ↔
      ∀ Q ∈ cQ, ∀ a : κ →₀ ℤ,
        colorCoboundaryDown K d (filteredDownColoring K d c a Q) ∈
          colorAntiSynchronySubmodule K d c := by
  rw [isDownBalanced_iff]
  refine ⟨fun ⟨heq, hanti⟩ Q hQ a ↦ ⟨fun e f hef ↦ ?_, fun e f hef ↦ ?_⟩,
    fun h ↦ ⟨fun e f hef Q hQ a ↦ ?_, fun e f hef Q hQ a ↦ ?_⟩⟩
  · rw [colorCoboundaryDown_filteredDownColoring, colorCoboundaryDown_filteredDownColoring,
      heq e f hef Q hQ a]
  · rw [colorCoboundaryDown_filteredDownColoring, colorCoboundaryDown_filteredDownColoring,
      hanti e f hef Q hQ a, neg_smul]
  · by_cases ha : a = 0
    · subst ha; simp
    · have hm := (h Q hQ a).1 e f hef
      rw [colorCoboundaryDown_filteredDownColoring,
        colorCoboundaryDown_filteredDownColoring] at hm
      exact zsmul_finsupp_inj ha hm
  · by_cases ha : a = 0
    · subst ha; simp
    · have hm := (h Q hQ a).2 e f hef
      rw [colorCoboundaryDown_filteredDownColoring, colorCoboundaryDown_filteredDownColoring,
        ← neg_smul] at hm
      exact zsmul_finsupp_inj ha hm

/-- Finite-range algorithmic criterion for `IsDownBalanced`: it suffices to test
`a = inducedDownColoring K d c v` as `v` ranges over `K.OrderedPrevCell d`. -/
theorem isDownBalanced_iff_forall_inducedDownColoring (d : ℕ)
    (cQ : Set (Set (K.OrderedPrevCell d))) (c : K.RealizationCell d → (κ →₀ ℤ)) :
    IsDownBalanced K d cQ c ↔
      ∀ Q ∈ cQ, ∀ v : K.OrderedPrevCell d,
        colorCoboundaryDown K d (filteredDownColoring K d c (inducedDownColoring K d c v) Q) ∈
          colorAntiSynchronySubmodule K d c := by
  classical
  rw [isDownBalanced_iff_mem_colorAntiSynchronySubmodule]
  refine ⟨fun h Q hQ v ↦ h Q hQ _, fun h Q hQ a ↦ ?_⟩
  by_cases ha : ∃ v : K.OrderedPrevCell d,
      inducedDownColoring K d c v = a ∨ inducedDownColoring K d c v = -a
  · rcases ha with ⟨v, rfl | hv⟩
    · exact h Q hQ v
    · have heq : filteredDownColoring K d c a Q =
          filteredDownColoring K d c (inducedDownColoring K d c v) Q := funext fun w ↦ by
        rw [filteredDownColoring_apply, filteredDownColoring_apply]
        refine if_congr ?_ rfl rfl
        rw [hv, neg_neg, or_comm]
      rw [heq]; exact h Q hQ v
  · push Not at ha
    have hzero : filteredDownColoring K d c a Q = 0 := funext fun w ↦ by
      rw [filteredDownColoring_apply, Pi.zero_apply]
      split_ifs with hw
      · exact False.elim (hw.2.elim (ha w).1 (ha w).2)
      · rfl
    rw [hzero, map_zero]; exact Submodule.zero_mem _

end AlgorithmicBalanceCriteria

end AntiSynchronySubspaces

/-! ### 2. Main classification of invariant anti-synchrony subspaces -/

section MainClassificationTheorem

private def evalColorLinear {κ : Type*} (val : κ → ℝ) : (κ →₀ ℤ) →+ ℝ :=
  Finsupp.liftAddHom fun k ↦
    { toFun := fun m : ℤ ↦ (m : ℝ) * val k
      map_zero' := by simp
      map_add' := fun m₁ m₂ ↦ by push_cast; ring }

private theorem evalColorLinear_single {κ : Type*} (val : κ → ℝ) (k : κ) (m : ℤ) :
    evalColorLinear val (Finsupp.single k m) = (m : ℝ) * val k := by simp [evalColorLinear]

private theorem evalColorLinear_zsmul {κ : Type*} (val : κ → ℝ) (r : ℤ) (a : κ →₀ ℤ) :
    evalColorLinear val (r • a) = (r : ℝ) * evalColorLinear val a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, mul_add]
  | single k m =>
    rw [Finsupp.smul_single, smul_eq_mul, evalColorLinear_single, evalColorLinear_single]
    push_cast; ring

private theorem exists_evalColorLinear_of_antiSynchrony {E κ : Type*}
    {c : E → (κ →₀ ℤ)} (hc : ∀ e, c e ∈ ColorBasis κ) {x : E → ℝ}
    (heq : ∀ s t, c s = c t → x s = x t) (hanti : ∀ s t, c s = -c t → x s = -x t) :
    ∃ val : κ → ℝ, ∀ e, evalColorLinear val (c e) = x e := by
  classical
  let val : κ → ℝ := fun k ↦
    if h1 : ∃ e, c e = Finsupp.single k 1 then x h1.choose
    else if h2 : ∃ e, c e = -Finsupp.single k 1 then -x h2.choose else 0
  refine ⟨val, fun e ↦ ?_⟩
  rcases mem_colorBasis_iff.mp (hc e) with h0 | ⟨k, hpos | hneg⟩
  · rw [h0, map_zero]; linarith [hanti e e (by rw [h0, neg_zero])]
  · have hex : ∃ e', c e' = Finsupp.single k 1 := ⟨e, hpos⟩
    simp only [hpos, evalColorLinear_single, Int.cast_one, one_mul, val, hex, ↓reduceDIte]
    exact heq hex.choose e (hex.choose_spec.trans hpos.symm)
  · rw [hneg, map_neg, evalColorLinear_single, Int.cast_one, one_mul]
    by_cases hex1 : ∃ e', c e' = Finsupp.single k 1
    · simp only [val, hex1, ↓reduceDIte]
      linarith [hanti e hex1.choose (by rw [hneg, hex1.choose_spec])]
    · have hex2 : ∃ e', c e' = -Finsupp.single k 1 := ⟨e, hneg⟩
      simp only [val, hex1, hex2, ↓reduceDIte, neg_neg]
      exact heq hex2.choose e (hex2.choose_spec.trans hneg.symm)

private theorem geom_bound_lt_pow {B M : ℝ} (hBM : B ≤ M - 1) (hM : 2 ≤ M) :
    ∀ n : ℕ, ∑ j ∈ Finset.range n, B * M ^ j < M ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ]
    have hpow : 0 < M ^ n := pow_pos (by linarith) n
    calc (∑ j ∈ Finset.range n, B * M ^ j) + B * M ^ n
        < M ^ n + (M - 1) * M ^ n :=
          add_lt_add_of_lt_of_le (geom_bound_lt_pow hBM hM n)
            (mul_le_mul_of_nonneg_right hBM hpow.le)
      _ = M ^ (n + 1) := by ring

private theorem exists_separating_val {κ : Type*} (W : Finset (κ →₀ ℤ)) :
    ∃ val : κ → ℝ, ∀ w ∈ W, w ≠ 0 → evalColorLinear val w ≠ 0 := by
  classical
  let S : Finset κ := W.biUnion Finsupp.support
  let eIdx : S ≃ Fin S.card := S.equivFin
  let Bnat : ℕ := W.sup fun w ↦ S.sup fun k ↦ (w k).natAbs
  let Mnat : ℕ := 2 * Bnat + 2
  have hM : (2 : ℝ) ≤ (Mnat : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
  have hBM : (Bnat : ℝ) ≤ (Mnat : ℝ) - 1 := by
    have h1 : ((Bnat + 1 : ℕ) : ℝ) ≤ (Mnat : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at h1; linarith
  let val : κ → ℝ := fun k ↦ if hk : k ∈ S then (Mnat : ℝ) ^ (eIdx ⟨k, hk⟩ : ℕ) else 0
  refine ⟨val, fun w hwW hw0 ↦ ?_⟩
  have hsupp : w.support ⊆ S := Finset.subset_biUnion_of_mem Finsupp.support hwW
  have heval : evalColorLinear val w =
      ∑ j : Fin S.card, ((w (eIdx.symm j).1 : ℤ) : ℝ) * (Mnat : ℝ) ^ (j : ℕ) := by
    have hw_sum : w = ∑ k ∈ S, Finsupp.single k (w k) := by
      ext k; change w k = Finsupp.lapply (R := ℤ) k (∑ x ∈ S, Finsupp.single x (w x))
      rw [map_sum, Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'
        change (Finsupp.single k' (w k')) k = 0
        exact Finsupp.single_eq_of_ne (Ne.symm hk')
      · intro hkS
        have hwk : w k = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hkS (hsupp h)
        simp [hwk]
    conv_lhs => rw [hw_sum]
    rw [map_sum, ← Finset.sum_attach S]
    refine (Finset.sum_congr rfl (g := fun k : S ↦ ((w k.1 : ℤ) : ℝ) * (Mnat : ℝ) ^ (eIdx k : ℕ))
      fun k _ ↦ ?_).trans (Fintype.sum_equiv eIdx _ _ fun _ ↦ by simp)
    rw [evalColorLinear_single]; simp [val, k.2]
  obtain ⟨k₀, hk₀⟩ := Finsupp.support_nonempty_iff.mpr hw0
  let J : Finset (Fin S.card) := Finset.univ.filter fun j ↦ w (eIdx.symm j).1 ≠ 0
  have hJne : J.Nonempty := ⟨eIdx ⟨k₀, hsupp hk₀⟩, by simp [J, Finsupp.mem_support_iff.mp hk₀]⟩
  let jMax : Fin S.card := J.max' hJne
  have hjMax_nz : w (eIdx.symm jMax).1 ≠ 0 := (Finset.mem_filter.mp (J.max'_mem hJne)).2
  have hjMax_ge : 1 ≤ |((w (eIdx.symm jMax).1 : ℤ) : ℝ)| := by
    have h1 : (1 : ℕ) ≤ (w (eIdx.symm jMax).1).natAbs :=
      Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hjMax_nz)
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact Nat.one_le_cast.mpr h1
  have hsplit : ∑ j : Fin S.card, ((w (eIdx.symm j).1 : ℤ) : ℝ) * (Mnat : ℝ) ^ (j : ℕ) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin S.card ↦ (j : ℕ) < (jMax : ℕ)),
        ((w (eIdx.symm j).1 : ℤ) : ℝ) * (Mnat : ℝ) ^ (j : ℕ)) +
      ((w (eIdx.symm jMax).1 : ℤ) : ℝ) * (Mnat : ℝ) ^ (jMax : ℕ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin S.card ↦ (j : ℕ) < (jMax : ℕ))]
    congr 1; rw [Finset.sum_eq_single jMax]
    · intro j hj hne
      have hgt : jMax < j :=
        lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hj).2) (Ne.symm hne)
      have hwj : w (eIdx.symm j).1 = 0 := by
        by_contra hnz
        exact not_le_of_gt hgt (J.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩))
      simp [hwj]
    · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl _⟩))
  have hM0 : (0 : ℝ) ≤ (Mnat : ℝ) := by linarith
  have htail : |∑ j ∈ Finset.univ.filter (fun j : Fin S.card ↦ (j : ℕ) < (jMax : ℕ)),
        ((w (eIdx.symm j).1 : ℤ) : ℝ) * (Mnat : ℝ) ^ (j : ℕ)| < (Mnat : ℝ) ^ (jMax : ℕ) := by
    calc |∑ j ∈ Finset.univ.filter (fun j : Fin S.card ↦ (j : ℕ) < (jMax : ℕ)),
          ((w (eIdx.symm j).1 : ℤ) : ℝ) * (Mnat : ℝ) ^ (j : ℕ)|
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin S.card ↦ (j : ℕ) < (jMax : ℕ)),
            |((w (eIdx.symm j).1 : ℤ) : ℝ) * (Mnat : ℝ) ^ (j : ℕ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin S.card ↦ (j : ℕ) < (jMax : ℕ)),
            (Bnat : ℝ) * (Mnat : ℝ) ^ (j : ℕ) := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hM0 _)]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hM0 _)
          have hle : (w (eIdx.symm j).1).natAbs ≤ Bnat :=
            (Finset.le_sup (f := fun k ↦ (w k).natAbs) (eIdx.symm j).2).trans
              (Finset.le_sup (f := fun w' : κ →₀ ℤ ↦ S.sup fun k ↦ (w' k).natAbs) hwW)
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          exact Nat.cast_le.mpr hle
      _ = ∑ r ∈ (Finset.univ.filter (fun j : Fin S.card ↦ (j : ℕ) < (jMax : ℕ))).image Fin.val,
            (Bnat : ℝ) * (Mnat : ℝ) ^ r :=
          (Finset.sum_image (f := fun r : ℕ ↦ (Bnat : ℝ) * (Mnat : ℝ) ^ r)
            fun _ _ _ _ h ↦ Fin.ext h).symm
      _ ≤ ∑ r ∈ Finset.range (jMax : ℕ), (Bnat : ℝ) * (Mnat : ℝ) ^ r :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun r hr ↦ by
              rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM0 _)
      _ < (Mnat : ℝ) ^ (jMax : ℕ) := geom_bound_lt_pow hBM hM (jMax : ℕ)
  have hhead : (Mnat : ℝ) ^ (jMax : ℕ) ≤
      |((w (eIdx.symm jMax).1 : ℤ) : ℝ) * (Mnat : ℝ) ^ (jMax : ℕ)| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hM0 _)]
    simpa using mul_le_mul_of_nonneg_right hjMax_ge (pow_nonneg hM0 (jMax : ℕ))
  rw [heval, hsplit]
  intro hzero
  have habs : |((w (eIdx.symm jMax).1 : ℤ) : ℝ) * (Mnat : ℝ) ^ (jMax : ℕ)| =
      |∑ j ∈ Finset.univ.filter (fun j : Fin S.card ↦ (j : ℕ) < (jMax : ℕ)),
        ((w (eIdx.symm j).1 : ℤ) : ℝ) * (Mnat : ℝ) ^ (j : ℕ)| := by
    rw [eq_neg_of_add_eq_zero_right hzero, abs_neg]
  linarith

private theorem block_sum_odd_eq_half_balance {T κ : Type*} [DecidableEq (κ →₀ ℤ)]
    (s : T → ℤ) (u : T → (κ →₀ ℤ)) (P : Finset T) (eval : (κ →₀ ℤ) →+ ℝ)
    {g : ℝ → ℝ} (hg : Function.Odd g) :
    ∑ t ∈ P, (s t : ℝ) * g (eval (u t)) =
      (1 / 2 : ℝ) * ∑ a ∈ P.image u ∪ P.image (fun t ↦ -u t),
        (((∑ t ∈ P with u t = a, s t) - (∑ t ∈ P with u t = -a, s t) : ℤ) : ℝ) *
          g (eval a) := by
  classical
  let A : Finset (κ →₀ ℤ) := P.image u ∪ P.image (fun t ↦ -u t)
  have h1 : ∑ a ∈ A, ((∑ t ∈ P with u t = a, s t : ℤ) : ℝ) * g (eval a) =
      ∑ t ∈ P, (s t : ℝ) * g (eval (u t)) := by
    have hstep : ∀ a ∈ A, ((∑ t ∈ P with u t = a, s t : ℤ) : ℝ) * g (eval a) =
        ∑ t ∈ P with u t = a, (s t : ℝ) * g (eval (u t)) := fun a _ ↦ by
      rw [Int.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_fiberwise_of_maps_to
      (fun t ht ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem u ht))]
  have h2 : ∑ a ∈ A, ((∑ t ∈ P with u t = -a, s t : ℤ) : ℝ) * g (eval a) =
      -(∑ t ∈ P, (s t : ℝ) * g (eval (u t))) := by
    have hstep : ∀ a ∈ A, ((∑ t ∈ P with u t = -a, s t : ℤ) : ℝ) * g (eval a) =
        -(∑ t ∈ P with (-u t) = a, (s t : ℝ) * g (eval (u t))) := fun a _ ↦ by
      rw [Int.cast_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr (by
          ext t; simp only [Finset.mem_filter]
          exact and_congr_right fun _ ↦ ⟨fun h ↦ by simp [h], fun h ↦ by simp [← h]⟩)
        fun t ht ↦ ?_
      rw [← (Finset.mem_filter.mp ht).2, map_neg, hg (eval (u t)), mul_neg]
    rw [Finset.sum_congr rfl hstep, Finset.sum_neg_distrib, ← Finset.sum_fiberwise_of_maps_to
      (fun t ht ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem (fun t' ↦ -u t') ht))]
  have hsub : ∑ a ∈ A,
      (((∑ t ∈ P with u t = a, s t) - (∑ t ∈ P with u t = -a, s t) : ℤ) : ℝ) * g (eval a) =
      (∑ a ∈ A, ((∑ t ∈ P with u t = a, s t : ℤ) : ℝ) * g (eval a)) -
        (∑ a ∈ A, ((∑ t ∈ P with u t = -a, s t : ℤ) : ℝ) * g (eval a)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by push_cast; ring
  change ∑ t ∈ P, (s t : ℝ) * g (eval (u t)) = (1 / 2 : ℝ) * ∑ a ∈ A, _
  rw [hsub, h1, h2]; ring

private theorem contDiff_lp_componentwise {T : Type*} [Finite T] {n : WithTop ℕ∞}
    (φ : T → ℝ → ℝ) (hφ : ∀ t, ContDiff ℝ n (φ t)) :
    ContDiff ℝ n (fun y : lp (fun _ : T ↦ ℝ) 2 ↦
      (⟨fun t ↦ φ t (y t), Memℓp.all _⟩ : lp (fun _ : T ↦ ℝ) 2)) := by
  classical
  let := Fintype.ofFinite T
  let basis : T → lp (fun _ : T ↦ ℝ) 2 := fun t ↦ lp.single 2 t 1
  have heq : (fun y : lp (fun _ : T ↦ ℝ) 2 ↦
      (⟨fun t ↦ φ t (y t), Memℓp.all _⟩ : lp (fun _ : T ↦ ℝ) 2)) =
      fun y ↦ ∑ t : T, φ t (innerSL ℝ (basis t) y) • basis t := by
    funext y; ext t
    rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single t]
    · simp [basis, innerSL_apply_apply, lp.inner_single_left]
    · intro t' _ ht'; simp [basis, lp.single_apply, Ne.symm ht']
    · simp
  rw [heq]
  exact ContDiff.sum fun t _ ↦
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (basis t)).contDiff.comp
      ((hφ t).comp (innerSL ℝ (basis t)).contDiff)

private theorem abstract_antiSynchrony_sufficiency {E T κ : Type*} [Finite E] [Finite T]
    (I : E → T → ℤ) {cP : Set (Set T)} (hcP : Setoid.IsPartition cP)
    {c : E → (κ →₀ ℤ)} (hc : ∀ e, c e ∈ ColorBasis κ)
    {Op : (lp (fun _ : T ↦ ℝ) 2 → lp (fun _ : T ↦ ℝ) 2) →
      lp (fun _ : E ↦ ℝ) 2 → lp (fun _ : E ↦ ℝ) 2}
    (hOp : ∀ f x e, Op f x e = ∑ᶠ t : T,
      (I e t : ℝ) * f ⟨fun t' ↦ ∑ᶠ e' : E, (I e' t' : ℝ) * x e', Memℓp.all _⟩ t)
    (hbal_eq : ∀ e₁ e₂, c e₁ = c e₂ → ∀ P ∈ cP, ∀ a : κ →₀ ℤ,
      (∑ᶠ t ∈ {t ∈ P | (∑ᶠ e : E, I e t • c e) = a}, I e₁ t) -
        (∑ᶠ t ∈ {t ∈ P | (∑ᶠ e : E, I e t • c e) = -a}, I e₁ t) =
      (∑ᶠ t ∈ {t ∈ P | (∑ᶠ e : E, I e t • c e) = a}, I e₂ t) -
        (∑ᶠ t ∈ {t ∈ P | (∑ᶠ e : E, I e t • c e) = -a}, I e₂ t))
    (hbal_neg : ∀ e₁ e₂, c e₁ = -c e₂ → ∀ P ∈ cP, ∀ a : κ →₀ ℤ,
      (∑ᶠ t ∈ {t ∈ P | (∑ᶠ e : E, I e t • c e) = a}, I e₁ t) -
        (∑ᶠ t ∈ {t ∈ P | (∑ᶠ e : E, I e t • c e) = -a}, I e₁ t) =
      -((∑ᶠ t ∈ {t ∈ P | (∑ᶠ e : E, I e t • c e) = a}, I e₂ t) -
        (∑ᶠ t ∈ {t ∈ P | (∑ᶠ e : E, I e t • c e) = -a}, I e₂ t)))
    {f : lp (fun _ : T ↦ ℝ) 2 → lp (fun _ : T ↦ ℝ) 2}
    (hf : IsPartitionedOddComponentwiseMap cP f)
    {x : lp (fun _ : E ↦ ℝ) 2}
    (hx_eq : ∀ s t, c s = c t → x s = x t) (hx_neg : ∀ s t, c s = -c t → x s = -x t) :
    (∀ s t, c s = c t → Op f x s = Op f x t) ∧
      (∀ s t, c s = -c t → Op f x s = -Op f x t) := by
  classical
  let := Fintype.ofFinite E; let := Fintype.ofFinite T
  obtain ⟨g, hg_odd, hg⟩ := (isPartitionedOddComponentwiseMap_iff_exists_block_coord hcP f).mp hf
  obtain ⟨val, hval⟩ := exists_evalColorLinear_of_antiSynchrony hc hx_eq hx_neg
  let u : T → (κ →₀ ℤ) := fun t ↦ ∑ᶠ e : E, I e t • c e
  let y : lp (fun _ : T ↦ ℝ) 2 := ⟨fun t' ↦ ∑ᶠ e' : E, (I e' t' : ℝ) * x e', Memℓp.all _⟩
  have hy : ∀ t : T, y t = evalColorLinear val (u t) := fun t ↦ by
    change (∑ᶠ e' : E, (I e' t : ℝ) * x e') = evalColorLinear val (∑ᶠ e : E, I e t • c e)
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [evalColorLinear_zsmul, hval e]
  have hOp_blocks : ∀ e : E, Op f x e =
      ∑ P : cP, (1 / 2 : ℝ) * ∑ a ∈ P.1.toFinset.image u ∪ P.1.toFinset.image (fun t ↦ -u t),
        (((∑ t ∈ P.1.toFinset with u t = a, I e t) -
          (∑ t ∈ P.1.toFinset with u t = -a, I e t) : ℤ) : ℝ) *
          g P (evalColorLinear val a) := fun e ↦ by
    rw [hOp f x e, ← finsum_mem_univ, ← hcP.sUnion_eq_univ,
      finsum_mem_sUnion hcP.pairwiseDisjoint (Set.toFinite cP) (fun P _ ↦ Set.toFinite P),
      ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [finsum_mem_eq_toFinset_sum, show ∑ t ∈ P.1.toFinset, (I e t : ℝ) * f y t =
      ∑ t ∈ P.1.toFinset, (I e t : ℝ) * g P (evalColorLinear val (u t)) from
        Finset.sum_congr rfl fun t ht ↦ by rw [hg P t (Set.mem_toFinset.mp ht) y, hy t]]
    exact block_sum_odd_eq_half_balance (I e) u P.1.toFinset (evalColorLinear val) (hg_odd P)
  have hconv : ∀ (P : cP) (a : κ →₀ ℤ) (e : E),
      (∑ t ∈ P.1.toFinset with u t = a, I e t) - (∑ t ∈ P.1.toFinset with u t = -a, I e t) =
      (∑ᶠ t ∈ {t ∈ P.1 | u t = a}, I e t) - (∑ᶠ t ∈ {t ∈ P.1 | u t = -a}, I e t) :=
    fun P a e ↦ by
      rw [finsum_mem_eq_toFinset_sum, finsum_mem_eq_toFinset_sum]
      congr 1 <;> (refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext t; simp)
  refine ⟨fun e₁ e₂ he₁₂ ↦ ?_, fun e₁ e₂ he₁₂ ↦ ?_⟩
  · rw [hOp_blocks e₁, hOp_blocks e₂]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hconv, hconv, hbal_eq e₁ e₂ he₁₂ P.1 P.2 a]
  · rw [hOp_blocks e₁, hOp_blocks e₂, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [← mul_neg]; congr 1; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hconv, hconv, hbal_neg e₁ e₂ he₁₂ P.1 P.2 a]; push_cast; ring

private theorem abstract_antiSynchrony_necessity {E T κ : Type*} [Finite E] [Finite T]
    {n : WithTop ℕ∞} (I : E → T → ℤ) {cP : Set (Set T)} (hcP : Setoid.IsPartition cP)
    (c : E → (κ →₀ ℤ))
    {Op : (lp (fun _ : T ↦ ℝ) 2 → lp (fun _ : T ↦ ℝ) 2) →
      lp (fun _ : E ↦ ℝ) 2 → lp (fun _ : E ↦ ℝ) 2}
    (hOp : ∀ f x e, Op f x e = ∑ᶠ t : T,
      (I e t : ℝ) * f ⟨fun t' ↦ ∑ᶠ e' : E, (I e' t' : ℝ) * x e', Memℓp.all _⟩ t)
    (hinv : ∀ f, ContDiff ℝ n f → IsPartitionedOddComponentwiseMap cP f →
      ∀ x : lp (fun _ : E ↦ ℝ) 2,
        (∀ s t, c s = c t → x s = x t) → (∀ s t, c s = -c t → x s = -x t) →
        (∀ s t, c s = c t → Op f x s = Op f x t) ∧
          (∀ s t, c s = -c t → Op f x s = -Op f x t)) :
    (∀ e₁ e₂, c e₁ = c e₂ → ∀ P ∈ cP, ∀ a : κ →₀ ℤ,
      (∑ᶠ t ∈ {t ∈ P | (∑ᶠ e : E, I e t • c e) = a}, I e₁ t) -
        (∑ᶠ t ∈ {t ∈ P | (∑ᶠ e : E, I e t • c e) = -a}, I e₁ t) =
      (∑ᶠ t ∈ {t ∈ P | (∑ᶠ e : E, I e t • c e) = a}, I e₂ t) -
        (∑ᶠ t ∈ {t ∈ P | (∑ᶠ e : E, I e t • c e) = -a}, I e₂ t)) ∧
    (∀ e₁ e₂, c e₁ = -c e₂ → ∀ P ∈ cP, ∀ a : κ →₀ ℤ,
      (∑ᶠ t ∈ {t ∈ P | (∑ᶠ e : E, I e t • c e) = a}, I e₁ t) -
        (∑ᶠ t ∈ {t ∈ P | (∑ᶠ e : E, I e t • c e) = -a}, I e₁ t) =
      -((∑ᶠ t ∈ {t ∈ P | (∑ᶠ e : E, I e t • c e) = a}, I e₂ t) -
        (∑ᶠ t ∈ {t ∈ P | (∑ᶠ e : E, I e t • c e) = -a}, I e₂ t))) := by
  classical
  let := Fintype.ofFinite E; let := Fintype.ofFinite T
  let u : T → (κ →₀ ℤ) := fun t ↦ ∑ᶠ e : E, I e t • c e
  let bal : Set T → (κ →₀ ℤ) → E → ℤ := fun P a e ↦
    (∑ᶠ t ∈ {t ∈ P | u t = a}, I e t) - (∑ᶠ t ∈ {t ∈ P | u t = -a}, I e t)
  have hprobe : ∀ (P₀ : Set T), P₀ ∈ cP → ∀ a₀ : κ →₀ ℤ,
      (∀ e₁ e₂, c e₁ = c e₂ → bal P₀ a₀ e₁ = bal P₀ a₀ e₂) ∧
      (∀ e₁ e₂, c e₁ = -c e₂ → bal P₀ a₀ e₁ = -bal P₀ a₀ e₂) := by
    intro P₀ hP₀ a₀
    by_cases ha0 : a₀ = 0
    · subst ha0; exact ⟨fun _ _ _ ↦ by simp [bal], fun _ _ _ ↦ by simp [bal]⟩
    let A₀ : Finset (κ →₀ ℤ) := P₀.toFinset.image u ∪ P₀.toFinset.image (fun t ↦ -u t)
    by_cases haA : a₀ ∈ A₀
    · let W : Finset (κ →₀ ℤ) :=
        insert a₀ (A₀ ∪ (A₀.biUnion fun a ↦ A₀.image fun b ↦ a - b) ∪
          (A₀.biUnion fun a ↦ A₀.image fun b ↦ a + b))
      obtain ⟨val, hval⟩ := exists_separating_val W
      let x : lp (fun _ : E ↦ ℝ) 2 := ⟨fun e ↦ evalColorLinear val (c e), Memℓp.all _⟩
      have hx_eq : ∀ s t, c s = c t → x s = x t :=
        fun _ _ hst ↦ congrArg (evalColorLinear val) hst
      have hx_neg : ∀ s t, c s = -c t → x s = -x t := fun s t hst ↦ by
        change evalColorLinear val (c s) = -evalColorLinear val (c t); rw [hst, map_neg]
      let B : Finset (κ →₀ ℤ) := A₀.filter fun b ↦ b ≠ a₀ ∧ b ≠ -a₀
      let g₀ : ℝ → ℝ := fun r ↦ r * ∏ b ∈ B, (r ^ 2 - (evalColorLinear val b) ^ 2)
      have hg₀_odd : Function.Odd g₀ := fun r ↦ by simp [g₀]
      have hg₀_smooth : ContDiff ℝ n g₀ :=
        contDiff_id.mul (contDiff_prod fun _ _ ↦ (contDiff_id.pow 2).sub contDiff_const)
      have hg₀_zero : ∀ b ∈ B, g₀ (evalColorLinear val b) = 0 := fun b hb ↦ by
        dsimp only [g₀]; rw [Finset.prod_eq_zero hb (by ring), mul_zero]
      have hg₀_nz : g₀ (evalColorLinear val a₀) ≠ 0 := by
        refine mul_ne_zero (hval a₀ (Finset.mem_insert_self _ _) ha0)
          (Finset.prod_ne_zero_iff.mpr fun b hb ↦ ?_)
        obtain ⟨hbA, hne1, hne2⟩ := Finset.mem_filter.mp hb
        have hsub : evalColorLinear val a₀ - evalColorLinear val b ≠ 0 := by
          rw [← map_sub]
          exact hval (a₀ - b) (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨a₀, haA, Finset.mem_image_of_mem _ hbA⟩)))) (sub_ne_zero.mpr (Ne.symm hne1))
        have hadd : evalColorLinear val a₀ + evalColorLinear val b ≠ 0 := by
          rw [← map_add]
          exact hval (a₀ + b) (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨a₀, haA, Finset.mem_image_of_mem _ hbA⟩)))
            fun hsum0 ↦ hne2 (eq_neg_of_add_eq_zero_right hsum0)
        rw [show (evalColorLinear val a₀) ^ 2 - (evalColorLinear val b) ^ 2 =
          (evalColorLinear val a₀ - evalColorLinear val b) *
            (evalColorLinear val a₀ + evalColorLinear val b) by ring]
        exact mul_ne_zero hsub hadd
      let f : lp (fun _ : T ↦ ℝ) 2 → lp (fun _ : T ↦ ℝ) 2 :=
        fun y ↦ ⟨fun t ↦ if t ∈ P₀ then g₀ (y t) else 0, Memℓp.all _⟩
      have hf_smooth : ContDiff ℝ n f :=
        contDiff_lp_componentwise (fun t r ↦ if t ∈ P₀ then g₀ r else 0) fun t ↦ by
          by_cases ht : t ∈ P₀ <;> simp [ht, hg₀_smooth, contDiff_const]
      have hf_part : IsPartitionedOddComponentwiseMap cP f := by
        rw [isPartitionedOddComponentwiseMap_iff_exists_coord]
        refine ⟨fun t r ↦ if t ∈ P₀ then g₀ r else 0,
          fun t r ↦ by by_cases ht : t ∈ P₀ <;> simp [ht, hg₀_odd r],
          fun P hP s hs t ht ↦ funext fun r ↦ ?_, fun _ _ ↦ rfl⟩
        by_cases hPP₀ : P = P₀
        · subst hPP₀; simp [hs, ht]
        · have hdisj := hcP.pairwiseDisjoint hP hP₀ hPP₀
          have hsP₀ : s ∉ P₀ := Set.disjoint_left.mp hdisj hs
          have htP₀ : t ∉ P₀ := Set.disjoint_left.mp hdisj ht
          simp [hsP₀, htP₀]
      have hOp_eval : ∀ e : E, Op f x e = (bal P₀ a₀ e : ℝ) * g₀ (evalColorLinear val a₀) := by
        intro e
        rw [hOp f x e, finsum_eq_sum_of_fintype]
        have hy_t : ∀ t : T,
            (⟨fun t' ↦ ∑ᶠ e' : E, (I e' t' : ℝ) * x e', Memℓp.all _⟩ :
              lp (fun _ : T ↦ ℝ) 2) t = evalColorLinear val (u t) := fun t ↦ by
          change (∑ᶠ e' : E, (I e' t : ℝ) * evalColorLinear val (c e')) =
            evalColorLinear val (∑ᶠ e' : E, I e' t • c e')
          rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ (evalColorLinear_zsmul val _ _).symm
        have hane : a₀ ≠ -a₀ := fun h ↦ ha0 (finsupp_int_eq_neg_self_iff.mp h)
        have hbal_eq : bal P₀ a₀ e =
            (∑ t : T, if t ∈ P₀ ∧ u t = a₀ then I e t else 0) -
              (∑ t : T, if t ∈ P₀ ∧ u t = -a₀ then I e t else 0) := by
          dsimp only [bal]
          rw [finsum_mem_eq_toFinset_sum, finsum_mem_eq_toFinset_sum,
            ← Finset.sum_filter, ← Finset.sum_filter]
          congr 1 <;> (refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext t; simp)
        rw [hbal_eq, Int.cast_sub, sub_mul, Int.cast_sum, Int.cast_sum,
          Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        change (I e t : ℝ) * (if t ∈ P₀ then g₀ _ else 0) = _
        rw [hy_t t]
        by_cases ht : t ∈ P₀
        · by_cases h1 : u t = a₀
          · simp [ht, h1, hane]
          · by_cases h2 : u t = -a₀
            · simp [ht, h2, hane.symm, hg₀_odd (evalColorLinear val a₀)]
            · have hutB : u t ∈ B := Finset.mem_filter.mpr
                ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem u (Set.mem_toFinset.mpr ht)),
                  h1, h2⟩
              simp [ht, h1, h2, hg₀_zero (u t) hutB]
        · simp [ht]
      have hres := hinv f hf_smooth hf_part x hx_eq hx_neg
      refine ⟨fun e₁ e₂ he₁₂ ↦ ?_, fun e₁ e₂ he₁₂ ↦ ?_⟩
      · have heval := hres.1 e₁ e₂ he₁₂
        rw [hOp_eval e₁, hOp_eval e₂] at heval
        exact Int.cast_inj.mp (mul_right_cancel₀ hg₀_nz heval)
      · have heval := hres.2 e₁ e₂ he₁₂
        rw [hOp_eval e₁, hOp_eval e₂, ← neg_mul, ← Int.cast_neg] at heval
        exact Int.cast_inj.mp (mul_right_cancel₀ hg₀_nz heval)
    · have h0 : ∀ e, bal P₀ a₀ e = 0 := fun e ↦ by
        have hempty1 : {t ∈ P₀ | u t = a₀} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦
          haA (ht.2 ▸ Finset.mem_union_left _
            (Finset.mem_image_of_mem u (Set.mem_toFinset.mpr ht.1)))
        have hempty2 : {t ∈ P₀ | u t = -a₀} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦
          haA ((show -u t = a₀ by rw [ht.2, neg_neg]) ▸ Finset.mem_union_right _
            (Finset.mem_image_of_mem (fun t' ↦ -u t') (Set.mem_toFinset.mpr ht.1)))
        dsimp only [bal]; rw [hempty1, hempty2]; simp
      exact ⟨fun _ _ _ ↦ by rw [h0, h0], fun _ _ _ ↦ by rw [h0, h0, neg_zero]⟩
  exact ⟨fun e₁ e₂ he₁₂ P hP a ↦ (hprobe P hP a).1 e₁ e₂ he₁₂,
    fun e₁ e₂ he₁₂ P hP a ↦ (hprobe P hP a).2 e₁ e₂ he₁₂⟩

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)] {κ : Type*}

private theorem upCoupling_coord_eq (d : ℕ)
    (fUp : K.HilbertChain (d + 1) → K.HilbertChain (d + 1))
    (x : K.HilbertChain d) (e : K.RealizationCell d) :
    upCoupling K d fUp x e = ∑ᶠ t : K.RealizationCell (d + 1),
      (incSign K d e t : ℝ) *
        fUp ⟨fun t' ↦ ∑ᶠ e' : K.RealizationCell d, (incSign K d e' t' : ℝ) * x e',
          Memℓp.all _⟩ t := by
  rw [upCoupling_apply, boundaryUp_apply]
  rw [show ContinuousLinearMap.adjoint (boundaryUp K d) x =
      ⟨fun t' ↦ ∑ᶠ e' : K.RealizationCell d, (incSign K d e' t' : ℝ) * x e', Memℓp.all _⟩ by
    ext t'; exact adjoint_boundaryUp_apply K d x t']

private theorem downCoupling_coord_eq (d : ℕ)
    (fDown : K.PrevHilbertChain d → K.PrevHilbertChain d)
    (x : K.HilbertChain d) (e : K.RealizationCell d) :
    downCoupling K d fDown x e = ∑ᶠ v : K.OrderedPrevCell d,
      (incSignPrev K d v e : ℝ) *
        fDown ⟨fun v' ↦ ∑ᶠ e' : K.RealizationCell d, (incSignPrev K d v' e' : ℝ) * x e',
          Memℓp.all _⟩ v := by
  rw [downCoupling_apply, adjoint_boundaryDown_apply]
  rw [show boundaryDown K d x =
      ⟨fun v' ↦ ∑ᶠ e' : K.RealizationCell d, (incSignPrev K d v' e' : ℝ) * x e', Memℓp.all _⟩ by
    ext v'; exact boundaryDown_apply K d x v']

/-- For any partition `cP` of `X_{d + 1}` and any anti-coloring `c` of `X_d`, the anti-synchrony
subspace `antiSynchronySubspace K d c` is invariant under `upCoupling K d fUp` for all
`fUp ∈ IsPartitionedOddComponentwiseMap cP` if and only if `IsUpBalanced K d cP c`. -/
theorem antiSynchronySubspace_upCoupling_invariant_iff (d : ℕ)
    {cP : Set (Set (K.RealizationCell (d + 1)))} (hcP : Setoid.IsPartition cP)
    {c : K.RealizationCell d → (κ →₀ ℤ)} (hc : IsAntiColoring K d c) :
    (∀ fUp, IsPartitionedOddComponentwiseMap cP fUp →
      Set.MapsTo (upCoupling K d fUp)
        (antiSynchronySubspace K d c) (antiSynchronySubspace K d c)) ↔
      IsUpBalanced K d cP c := by
  simp only [isUpBalanced_iff, upBalanceCoeff_def, inducedUpColoring_def]
  exact ⟨fun hinv ↦ abstract_antiSynchrony_necessity (n := ⊤) (incSign K d) hcP c
      (upCoupling_coord_eq K d) fun f _ hf _ hx1 hx2 ↦ hinv f hf ⟨hx1, hx2⟩,
    fun ⟨hbal1, hbal2⟩ fUp hfUp _ hx ↦ abstract_antiSynchrony_sufficiency (incSign K d) hcP
      (isAntiColoring_iff.mp hc) (upCoupling_coord_eq K d) hbal1 hbal2 hfUp hx.1 hx.2⟩

/-- `C^n` (`ContDiff ℝ n`, `n : WithTop ℕ∞`) strengthening of the upper anti-synchrony
classification: invariance under `ContDiff ℝ n` maps in the partitioned odd componentwise family
already characterizes `IsUpBalanced K d cP c`. -/
theorem antiSynchronySubspace_contDiff_upCoupling_invariant_iff (d : ℕ) (n : WithTop ℕ∞)
    {cP : Set (Set (K.RealizationCell (d + 1)))} (hcP : Setoid.IsPartition cP)
    {c : K.RealizationCell d → (κ →₀ ℤ)} (hc : IsAntiColoring K d c) :
    (∀ fUp, ContDiff ℝ n fUp → IsPartitionedOddComponentwiseMap cP fUp →
      Set.MapsTo (upCoupling K d fUp)
        (antiSynchronySubspace K d c) (antiSynchronySubspace K d c)) ↔
      IsUpBalanced K d cP c := by
  refine ⟨fun hinv ↦ ?_,
    fun hbal fUp _ hfUp ↦ (antiSynchronySubspace_upCoupling_invariant_iff K d hcP hc).mpr hbal
      fUp hfUp⟩
  simp only [isUpBalanced_iff, upBalanceCoeff_def, inducedUpColoring_def]
  exact abstract_antiSynchrony_necessity (n := n) (incSign K d) hcP c (upCoupling_coord_eq K d)
    fun f hsm hf _ hx1 hx2 ↦ hinv f hsm hf ⟨hx1, hx2⟩

/-- Smooth (`ContDiff ℝ ∞`) strengthening of the upper anti-synchrony classification: invariance
under smooth maps in the partitioned odd componentwise family characterizes
`IsUpBalanced K d cP c`. -/
theorem antiSynchronySubspace_smooth_upCoupling_invariant_iff (d : ℕ)
    {cP : Set (Set (K.RealizationCell (d + 1)))} (hcP : Setoid.IsPartition cP)
    {c : K.RealizationCell d → (κ →₀ ℤ)} (hc : IsAntiColoring K d c) :
    (∀ fUp, ContDiff ℝ ∞ fUp → IsPartitionedOddComponentwiseMap cP fUp →
      Set.MapsTo (upCoupling K d fUp)
        (antiSynchronySubspace K d c) (antiSynchronySubspace K d c)) ↔
      IsUpBalanced K d cP c :=
  antiSynchronySubspace_contDiff_upCoupling_invariant_iff K d ∞ hcP hc

/-- For any partition `cQ` of `X_{d - 1}` and any anti-coloring `c` of `X_d`, the anti-synchrony
subspace `antiSynchronySubspace K d c` is invariant under `downCoupling K d fDown` for all
`fDown ∈ IsPartitionedOddComponentwiseMap cQ` if and only if `IsDownBalanced K d cQ c`. -/
theorem antiSynchronySubspace_downCoupling_invariant_iff (d : ℕ)
    {cQ : Set (Set (K.OrderedPrevCell d))} (hcQ : Setoid.IsPartition cQ)
    {c : K.RealizationCell d → (κ →₀ ℤ)} (hc : IsAntiColoring K d c) :
    (∀ fDown, IsPartitionedOddComponentwiseMap cQ fDown →
      Set.MapsTo (downCoupling K d fDown)
        (antiSynchronySubspace K d c) (antiSynchronySubspace K d c)) ↔
      IsDownBalanced K d cQ c := by
  simp only [isDownBalanced_iff, downBalanceCoeff_def, inducedDownColoring_def]
  exact ⟨fun hinv ↦ abstract_antiSynchrony_necessity (n := ⊤) (fun e v ↦ incSignPrev K d v e)
      hcQ c (downCoupling_coord_eq K d) fun f _ hf _ hx1 hx2 ↦ hinv f hf ⟨hx1, hx2⟩,
    fun ⟨hbal1, hbal2⟩ fDown hfDown _ hx ↦ abstract_antiSynchrony_sufficiency
      (fun e v ↦ incSignPrev K d v e) hcQ (isAntiColoring_iff.mp hc) (downCoupling_coord_eq K d)
      hbal1 hbal2 hfDown hx.1 hx.2⟩

/-- `C^n` (`ContDiff ℝ n`, `n : WithTop ℕ∞`) strengthening of the lower anti-synchrony
classification: invariance under `ContDiff ℝ n` maps in the partitioned odd componentwise family
already characterizes `IsDownBalanced K d cQ c`. -/
theorem antiSynchronySubspace_contDiff_downCoupling_invariant_iff (d : ℕ) (n : WithTop ℕ∞)
    {cQ : Set (Set (K.OrderedPrevCell d))} (hcQ : Setoid.IsPartition cQ)
    {c : K.RealizationCell d → (κ →₀ ℤ)} (hc : IsAntiColoring K d c) :
    (∀ fDown, ContDiff ℝ n fDown → IsPartitionedOddComponentwiseMap cQ fDown →
      Set.MapsTo (downCoupling K d fDown)
        (antiSynchronySubspace K d c) (antiSynchronySubspace K d c)) ↔
      IsDownBalanced K d cQ c := by
  refine ⟨fun hinv ↦ ?_,
    fun hbal fDown _ hfDown ↦ (antiSynchronySubspace_downCoupling_invariant_iff K d hcQ hc).mpr
      hbal fDown hfDown⟩
  simp only [isDownBalanced_iff, downBalanceCoeff_def, inducedDownColoring_def]
  exact abstract_antiSynchrony_necessity (n := n) (fun e v ↦ incSignPrev K d v e) hcQ c
    (downCoupling_coord_eq K d) fun f hsm hf _ hx1 hx2 ↦ hinv f hsm hf ⟨hx1, hx2⟩

/-- Smooth (`ContDiff ℝ ∞`) strengthening of the lower anti-synchrony classification: invariance
under smooth maps in the partitioned odd componentwise family characterizes
`IsDownBalanced K d cQ c`. -/
theorem antiSynchronySubspace_smooth_downCoupling_invariant_iff (d : ℕ)
    {cQ : Set (Set (K.OrderedPrevCell d))} (hcQ : Setoid.IsPartition cQ)
    {c : K.RealizationCell d → (κ →₀ ℤ)} (hc : IsAntiColoring K d c) :
    (∀ fDown, ContDiff ℝ ∞ fDown → IsPartitionedOddComponentwiseMap cQ fDown →
      Set.MapsTo (downCoupling K d fDown)
        (antiSynchronySubspace K d c) (antiSynchronySubspace K d c)) ↔
      IsDownBalanced K d cQ c :=
  antiSynchronySubspace_contDiff_downCoupling_invariant_iff K d ∞ hcQ hc

end MainClassificationTheorem

end Papers.arxiv_2204_08350
