module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Alberto Ravagnani,
   Emina Soljanin, "Dual-Code Bounds on Multiple Concurrent (Local) Data Recovery",
   arXiv:2201.07503 (v2), https://arxiv.org/abs/2201.07503. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07503.SecondDualBound

/-!
# Finite-Field Worked Examples from `arXiv:2201.07503v2`

This module formalizes and verifies the two finite-field worked examples from Subsection IV-B of
Alfarano, Ravagnani, and Soljanin (`arXiv:2201.07503v2`):

- `Papers.arxiv_2201_07503.f8ExMatrix`,
  `Papers.arxiv_2201_07503.f8Ex_dualDistance`,
  `Papers.arxiv_2201_07503.f8Ex_params`,
  `Papers.arxiv_2201_07503.f8Ex_second_bound`: Example (`forarxiv.tex`, lines 723–744) for
  the non-systematic `[5, 3]_8` generator matrix over `F_8 = F_2[α]` (`α^3 + α + 1 = 0`),
  computing `d^⊥ = 2`, `(δ_i^1, ω_i, δ_i^2)`, and the Second Dual Distance Bound.
- `Papers.arxiv_2201_07503.f7ExMatrix`,
  `Papers.arxiv_2201_07503.f7Ex_dualDistance`,
  `Papers.arxiv_2201_07503.f7Ex_params`,
  `Papers.arxiv_2201_07503.f7Ex_bounds`,
  `Papers.arxiv_2201_07503.f7Ex_second_strictly_stronger`: Example (`forarxiv.tex`, lines 790–818)
  for the systematic `[5, 3]_7` generator matrix with `d^⊥ = 2`, proving strict containment of the
  Second Dual Distance Bound inside the First Dual Distance Bound.
-/

@[expose] public section

open scoped Matrix
open TauCeti (hammingNorm_eq_ncard_support)

namespace Papers.arxiv_2201_07503

section ParamHelpers

private def computableWeight {F ι : Type*} [Zero F] [DecidableEq F] [Fintype ι]
    (x : ι → F) : ℕ :=
  (Finset.univ.filter fun u ↦ x u ≠ 0).card

private lemma hammingNorm_eq_computableWeight {F ι : Type*} [Zero F] [DecidableEq F]
    [Fintype ι] (x : ι → F) :
    hammingNorm x = computableWeight x := by
  rw [hammingNorm_eq_ncard_support, computableWeight, ← Set.ncard_coe_finset]
  congr 1
  ext u
  simp

private lemma hammingNorm_smul_ne_zero {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {c : F} (hc : c ≠ 0) (x : ι → F) :
    hammingNorm (c • x) = hammingNorm x := by
  rw [hammingNorm_eq_ncard_support, hammingNorm_eq_ncard_support]
  congr 1
  ext u
  simp [hc]

private lemma finset_sInf_eq_min' (W : Finset ℕ) (hW : W.Nonempty) :
    sInf (W : Set ℕ) = W.min' hW :=
  le_antisymm
    (Nat.sInf_le (Finset.mem_coe.mpr (Finset.min'_mem W hW)))
    (le_csInf (Finset.coe_nonempty.mpr hW) fun _ hw ↦ Finset.min'_le W _ (Finset.mem_coe.mp hw))

private lemma deltaOneParam_eq_min' {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (i : Fin k) (W : Finset ℕ)
    (hW_eq : dualExtendedSupportWeights G i = W) (hW : W.Nonempty) :
    deltaOneParam G i = W.min' hW := by
  rw [deltaOneParam_def, hW_eq]
  exact finset_sInf_eq_min' W hW

private lemma deltaTwoParam_eq_min'_filter {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (i : Fin k) (W : Finset ℕ)
    (hW_eq : dualExtendedSupportWeights G i = W) (hW : W.Nonempty) :
    deltaTwoParam G i =
      let S := W.filter (fun w ↦ W.min' hW < w)
      if h : S.Nonempty then S.min' h else W.min' hW := by
  have hd1 : deltaOneParam G i = W.min' hW := deltaOneParam_eq_min' G i W hW_eq hW
  rw [deltaTwoParam_def, hW_eq, hd1]
  dsimp only
  split_ifs with h
  · exact finset_sInf_eq_min' _ h
  · rfl

private lemma omegaParam_eq_card_param {F P : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype P] {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (i : Fin k)
    (param : P → Fin (n + 1) → F)
    (hparam_iff : ∀ x : Fin (n + 1) → F,
      (x ∈ (extendedGenMatrix G i).generatedBy.euclideanDual ∧ x (Fin.last n) = 1) ↔
        ∃ p : P, param p = x)
    (hparam_inj : Function.Injective param) :
    omegaParam G i =
      (Finset.univ.filter fun p : P ↦
        hammingNorm (param p) = deltaOneParam G i).card := by
  classical
  let AllMin := Finset.univ.filter fun x : Fin (n + 1) → F ↦
    x ∈ (extendedGenMatrix G i).generatedBy.euclideanDual ∧
      x (Fin.last n) ≠ 0 ∧ hammingNorm x = deltaOneParam G i
  let UnitsF := Finset.univ.filter fun c : F ↦ c ≠ 0
  let ParamMin := Finset.univ.filter fun p : P ↦
    hammingNorm (param p) = deltaOneParam G i
  have hunits : UnitsF.card = Fintype.card F - 1 := by
    have hcomp : UnitsF = Finset.univ.erase (0 : F) := by ext c; simp [UnitsF]
    rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hq : 0 < Fintype.card F - 1 := by
    have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    omega
  have hnorm : ∀ x : Fin (n + 1) → F,
      x ∈ (extendedGenMatrix G i).generatedBy.euclideanDual → x (Fin.last n) ≠ 0 →
      (x (Fin.last n))⁻¹ • x ∈ (extendedGenMatrix G i).generatedBy.euclideanDual ∧
        ((x (Fin.last n))⁻¹ • x) (Fin.last n) = 1 := by
    intro x hxd hxl
    refine ⟨Submodule.smul_mem _ _ hxd, ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hxl]
  have hbij : AllMin.card = (UnitsF ×ˢ ParamMin).card := by
    refine Finset.card_bij
      (fun x hx ↦
        let hx' := (Finset.mem_filter.mp hx).2
        (x (Fin.last n), Classical.choose ((hparam_iff ((x (Fin.last n))⁻¹ • x)).mp
          (hnorm x hx'.1 hx'.2.1))))
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun q hq_mem ↦ ?_)
    · simp only [AllMin, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hp_spec := Classical.choose_spec
        ((hparam_iff ((x (Fin.last n))⁻¹ • x)).mp (hnorm x hx.1 hx.2.1))
      rw [Finset.mem_product]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [hp_spec, hammingNorm_smul_ne_zero (inv_ne_zero hx.2.1) x, hx.2.2]
    · have hc : x₁ (Fin.last n) = x₂ (Fin.last n) := congrArg Prod.fst h
      have hp_eq :
          Classical.choose ((hparam_iff ((x₁ (Fin.last n))⁻¹ • x₁)).mp
            (hnorm x₁ (Finset.mem_filter.mp hx₁).2.1 (Finset.mem_filter.mp hx₁).2.2.1)) =
          Classical.choose ((hparam_iff ((x₂ (Fin.last n))⁻¹ • x₂)).mp
            (hnorm x₂ (Finset.mem_filter.mp hx₂).2.1 (Finset.mem_filter.mp hx₂).2.2.1)) :=
        congrArg Prod.snd h
      simp only [AllMin, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have hp₁ := Classical.choose_spec
        ((hparam_iff ((x₁ (Fin.last n))⁻¹ • x₁)).mp (hnorm x₁ hx₁.1 hx₁.2.1))
      have hp₂ := Classical.choose_spec
        ((hparam_iff ((x₂ (Fin.last n))⁻¹ • x₂)).mp (hnorm x₂ hx₂.1 hx₂.2.1))
      have hy_eq : (x₁ (Fin.last n))⁻¹ • x₁ = (x₂ (Fin.last n))⁻¹ • x₂ := by
        rw [← hp₁, ← hp₂, hp_eq]
      calc x₁ = x₁ (Fin.last n) • ((x₁ (Fin.last n))⁻¹ • x₁) :=
            (smul_inv_smul₀ hx₁.2.1 x₁).symm
        _ = x₂ (Fin.last n) • ((x₂ (Fin.last n))⁻¹ • x₂) := by rw [hy_eq, hc]
        _ = x₂ := smul_inv_smul₀ hx₂.2.1 x₂
    · rw [Finset.mem_product] at hq_mem
      have hc0 : q.1 ≠ 0 := (Finset.mem_filter.mp hq_mem.1).2
      have hwt : hammingNorm (param q.2) = deltaOneParam G i := (Finset.mem_filter.mp hq_mem.2).2
      obtain ⟨hdual, hlast⟩ := (hparam_iff (param q.2)).mpr ⟨q.2, rfl⟩
      have hx_last : (q.1 • param q.2) (Fin.last n) = q.1 := by
        rw [Pi.smul_apply, smul_eq_mul, hlast, mul_one]
      have hx_last_ne : (q.1 • param q.2) (Fin.last n) ≠ 0 := by
        rw [hx_last]
        exact hc0
      have hx_dual : (q.1 • param q.2) ∈ (extendedGenMatrix G i).generatedBy.euclideanDual :=
        Submodule.smul_mem _ _ hdual
      refine ⟨q.1 • param q.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_dual, hx_last_ne,
          (hammingNorm_smul_ne_zero hc0 _).trans hwt⟩, ?_⟩
      ext1
      · exact hx_last
      · apply hparam_inj
        have hy_eq :
            ((q.1 • param q.2) (Fin.last n))⁻¹ • (q.1 • param q.2) = param q.2 := by
          rw [hx_last, inv_smul_smul₀ hc0]
        have hp_spec := Classical.choose_spec
          ((hparam_iff (((q.1 • param q.2) (Fin.last n))⁻¹ • (q.1 • param q.2))).mp
            (hnorm _ hx_dual hx_last_ne))
        exact hp_spec.trans hy_eq
  rw [omegaParam_def]
  dsimp only
  have h1 : AllMin.card / (Fintype.card F - 1) = ParamMin.card := by
    rw [hbij, Finset.card_product, hunits, Nat.mul_div_cancel_left _ hq]
  convert h1 using 3; ext x;
    simp only [AllMin, Finset.mem_filter, Finset.mem_univ, true_and]

end ParamHelpers

section F8Example

local instance instFactPrime2 : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Computable 8-element model of `F_8 = F_2[α]` (`α^3 + α + 1 = 0`) represented in the basis
`{1, α, α^2}` over `F_2`. -/
@[ext]
structure F8 where
  /-- Constant coefficient in the `{1, α, α^2}` basis. -/
  c0 : ZMod 2
  /-- Linear coefficient in the `{1, α, α^2}` basis. -/
  c1 : ZMod 2
  /-- Quadratic coefficient in the `{1, α, α^2}` basis. -/
  c2 : ZMod 2
  deriving DecidableEq, Fintype

/-- Primitive element `α ∈ F_8` satisfying `α^3 + α + 1 = 0`. -/
def f8Alpha : F8 := ⟨0, 1, 0⟩

/-- Coordinatewise addition in `F8`. -/
def f8Add (a b : F8) : F8 := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩

/-- Polynomial multiplication modulo `α^3 + α + 1 = 0` in `F8`. -/
def f8Mul (a b : F8) : F8 :=
  let p0 := a.c0 * b.c0
  let p1 := a.c0 * b.c1 + a.c1 * b.c0
  let p2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let p3 := a.c1 * b.c2 + a.c2 * b.c1
  let p4 := a.c2 * b.c2
  ⟨p0 + p3, p1 + p3 + p4, p2 + p4⟩

/-- Natural-number power in `F8`. -/
def f8Pow (a : F8) : ℕ → F8
  | 0 => ⟨1, 0, 0⟩
  | n + 1 => f8Mul (f8Pow a n) a

instance : CommRing F8 where
  zero := ⟨0, 0, 0⟩
  one := ⟨1, 0, 0⟩
  add := f8Add
  neg a := a
  sub := f8Add
  mul := f8Mul
  natCast n := ⟨(n : ZMod 2), 0, 0⟩
  intCast n := ⟨(n : ZMod 2), 0, 0⟩
  nsmul n a := ⟨n • a.c0, n • a.c1, n • a.c2⟩
  zsmul n a := ⟨n • a.c0, n • a.c1, n • a.c2⟩
  npow n a := f8Pow a n
  add_assoc := by rintro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ ⟨c0, c1, c2⟩; ext <;> exact add_assoc _ _ _
  zero_add := by rintro ⟨a0, a1, a2⟩; ext <;> exact zero_add _
  add_zero := by rintro ⟨a0, a1, a2⟩; ext <;> exact add_zero _
  nsmul_zero := by rintro ⟨a0, a1, a2⟩; ext <;> exact zero_nsmul _
  nsmul_succ n := by rintro ⟨a0, a1, a2⟩; ext <;> exact succ_nsmul _ n
  zsmul_zero' := by rintro ⟨a0, a1, a2⟩; ext <;> exact zero_zsmul _
  zsmul_succ' n := by
    rintro ⟨a0, a1, a2⟩
    ext <;> change ((n : ℤ) + 1) • _ = (n : ℤ) • _ + _ <;> rw [add_zsmul, one_zsmul]
  zsmul_neg' n := by
    rintro ⟨a0, a1, a2⟩
    have hneg2 : ∀ u : ZMod 2, -u = u := by decide
    ext
    · change (Int.negSucc n) • a0 = ((n + 1 : ℕ) • a0)
      rw [negSucc_zsmul]; exact hneg2 _
    · change (Int.negSucc n) • a1 = ((n + 1 : ℕ) • a1)
      rw [negSucc_zsmul]; exact hneg2 _
    · change (Int.negSucc n) • a2 = ((n + 1 : ℕ) • a2)
      rw [negSucc_zsmul]; exact hneg2 _
  neg_add_cancel := by
    rintro ⟨a0, a1, a2⟩
    fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> decide
  add_comm := by rintro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩; ext <;> exact add_comm _ _
  mul_assoc := by
    rintro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ ⟨c0, c1, c2⟩
    ext
    · change (a0 * b0 + (a1 * b2 + a2 * b1)) * c0 +
        ((a0 * b1 + a1 * b0 + (a1 * b2 + a2 * b1) + a2 * b2) * c2 +
          (a0 * b2 + a1 * b1 + a2 * b0 + a2 * b2) * c1) =
        a0 * (b0 * c0 + (b1 * c2 + b2 * c1)) +
          (a1 * (b0 * c2 + b1 * c1 + b2 * c0 + b2 * c2) +
            a2 * (b0 * c1 + b1 * c0 + (b1 * c2 + b2 * c1) + b2 * c2))
      ring
    · change (a0 * b0 + (a1 * b2 + a2 * b1)) * c1 +
        (a0 * b1 + a1 * b0 + (a1 * b2 + a2 * b1) + a2 * b2) * c0 +
        ((a0 * b1 + a1 * b0 + (a1 * b2 + a2 * b1) + a2 * b2) * c2 +
          (a0 * b2 + a1 * b1 + a2 * b0 + a2 * b2) * c1) +
        (a0 * b2 + a1 * b1 + a2 * b0 + a2 * b2) * c2 =
        a0 * (b0 * c1 + b1 * c0 + (b1 * c2 + b2 * c1) + b2 * c2) +
          a1 * (b0 * c0 + (b1 * c2 + b2 * c1)) +
          (a1 * (b0 * c2 + b1 * c1 + b2 * c0 + b2 * c2) +
            a2 * (b0 * c1 + b1 * c0 + (b1 * c2 + b2 * c1) + b2 * c2)) +
          a2 * (b0 * c2 + b1 * c1 + b2 * c0 + b2 * c2)
      ring
    · change (a0 * b0 + (a1 * b2 + a2 * b1)) * c2 +
        (a0 * b1 + a1 * b0 + (a1 * b2 + a2 * b1) + a2 * b2) * c1 +
        (a0 * b2 + a1 * b1 + a2 * b0 + a2 * b2) * c0 +
        (a0 * b2 + a1 * b1 + a2 * b0 + a2 * b2) * c2 =
        a0 * (b0 * c2 + b1 * c1 + b2 * c0 + b2 * c2) +
          a1 * (b0 * c1 + b1 * c0 + (b1 * c2 + b2 * c1) + b2 * c2) +
          a2 * (b0 * c0 + (b1 * c2 + b2 * c1)) +
          a2 * (b0 * c2 + b1 * c1 + b2 * c0 + b2 * c2)
      ring
  one_mul := by
    rintro ⟨a0, a1, a2⟩
    ext
    · change 1 * a0 + (0 * a2 + 0 * a1) = a0; ring
    · change 1 * a1 + 0 * a0 + (0 * a2 + 0 * a1) + 0 * a2 = a1; ring
    · change 1 * a2 + 0 * a1 + 0 * a0 + 0 * a2 = a2; ring
  mul_one := by
    rintro ⟨a0, a1, a2⟩
    ext
    · change a0 * 1 + (a1 * 0 + a2 * 0) = a0; ring
    · change a0 * 0 + a1 * 1 + (a1 * 0 + a2 * 0) + a2 * 0 = a1; ring
    · change a0 * 0 + a1 * 0 + a2 * 1 + a2 * 0 = a2; ring
  left_distrib := by
    rintro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ ⟨c0, c1, c2⟩
    ext
    · change a0 * (b0 + c0) + (a1 * (b2 + c2) + a2 * (b1 + c1)) =
        (a0 * b0 + (a1 * b2 + a2 * b1)) + (a0 * c0 + (a1 * c2 + a2 * c1))
      ring
    · change a0 * (b1 + c1) + a1 * (b0 + c0) +
        (a1 * (b2 + c2) + a2 * (b1 + c1)) + a2 * (b2 + c2) =
        (a0 * b1 + a1 * b0 + (a1 * b2 + a2 * b1) + a2 * b2) +
          (a0 * c1 + a1 * c0 + (a1 * c2 + a2 * c1) + a2 * c2)
      ring
    · change a0 * (b2 + c2) + a1 * (b1 + c1) + a2 * (b0 + c0) + a2 * (b2 + c2) =
        (a0 * b2 + a1 * b1 + a2 * b0 + a2 * b2) + (a0 * c2 + a1 * c1 + a2 * c0 + a2 * c2)
      ring
  right_distrib := by
    rintro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ ⟨c0, c1, c2⟩
    ext
    · change (a0 + b0) * c0 + ((a1 + b1) * c2 + (a2 + b2) * c1) =
        (a0 * c0 + (a1 * c2 + a2 * c1)) + (b0 * c0 + (b1 * c2 + b2 * c1))
      ring
    · change (a0 + b0) * c1 + (a1 + b1) * c0 +
        ((a1 + b1) * c2 + (a2 + b2) * c1) + (a2 + b2) * c2 =
        (a0 * c1 + a1 * c0 + (a1 * c2 + a2 * c1) + a2 * c2) +
          (b0 * c1 + b1 * c0 + (b1 * c2 + b2 * c1) + b2 * c2)
      ring
    · change (a0 + b0) * c2 + (a1 + b1) * c1 + (a2 + b2) * c0 + (a2 + b2) * c2 =
        (a0 * c2 + a1 * c1 + a2 * c0 + a2 * c2) + (b0 * c2 + b1 * c1 + b2 * c0 + b2 * c2)
      ring
  zero_mul := by
    rintro ⟨a0, a1, a2⟩
    ext
    · change 0 * a0 + (0 * a2 + 0 * a1) = 0; ring
    · change 0 * a1 + 0 * a0 + (0 * a2 + 0 * a1) + 0 * a2 = 0; ring
    · change 0 * a2 + 0 * a1 + 0 * a0 + 0 * a2 = 0; ring
  mul_zero := by
    rintro ⟨a0, a1, a2⟩
    ext
    · change a0 * 0 + (a1 * 0 + a2 * 0) = 0; ring
    · change a0 * 0 + a1 * 0 + (a1 * 0 + a2 * 0) + a2 * 0 = 0; ring
    · change a0 * 0 + a1 * 0 + a2 * 0 + a2 * 0 = 0; ring
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  natCast_zero := rfl
  natCast_succ n := by
    ext
    · change ((n + 1 : ℕ) : ZMod 2) = (n : ZMod 2) + 1
      exact Nat.cast_add_one n
    · rfl
    · rfl
  intCast_ofNat _ := rfl
  intCast_negSucc n := by
    ext
    · change (Int.negSucc n : ZMod 2) = ((n + 1 : ℕ) : ZMod 2)
      rw [Int.cast_negSucc]
      have hneg2 : ∀ u : ZMod 2, -u = u := by decide
      exact hneg2 _
    · rfl
    · rfl
  sub_eq_add_neg _ _ := rfl
  mul_comm := by
    rintro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩
    ext
    · change a0 * b0 + (a1 * b2 + a2 * b1) = b0 * a0 + (b1 * a2 + b2 * a1); ring
    · change a0 * b1 + a1 * b0 + (a1 * b2 + a2 * b1) + a2 * b2 =
        b0 * a1 + b1 * a0 + (b1 * a2 + b2 * a1) + b2 * a2
      ring
    · change a0 * b2 + a1 * b1 + a2 * b0 + a2 * b2 =
        b0 * a2 + b1 * a1 + b2 * a0 + b2 * a2
      ring

instance : Field F8 where
  inv a := if a = 0 then 0 else f8Pow a 6
  exists_pair_ne := ⟨0, 1, by intro h; have h0 := congrArg F8.c0 h; cases h0⟩
  mul_inv_cancel := by
    rintro ⟨a0, a1, a2⟩ ha
    fin_cases a0 <;> fin_cases a1 <;> fin_cases a2
    · exact absurd rfl ha
    all_goals rfl
  inv_zero := rfl
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

/-- `α^3 + α + 1 = 0` in `F8`. -/
theorem f8Alpha_spec : f8Alpha ^ 3 + f8Alpha + 1 = 0 := rfl

/-- The `[5, 3]_8` generator matrix from Example (lines 726–730):
`G = [[1, α, α^4, α, α^3], [α, α^3, α, α^6, α^5], [α^2, α, α^4, α^2, α^3]]`. -/
def f8ExMatrix : Matrix (Fin 3) (Fin 5) F8 :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => ⟨0, 1, 0⟩
    | 0, 2 => ⟨0, 1, 1⟩
    | 0, 3 => ⟨0, 1, 0⟩
    | 0, 4 => ⟨1, 1, 0⟩
    | 1, 0 => ⟨0, 1, 0⟩
    | 1, 1 => ⟨1, 1, 0⟩
    | 1, 2 => ⟨0, 1, 0⟩
    | 1, 3 => ⟨1, 0, 1⟩
    | 1, 4 => ⟨1, 1, 1⟩
    | 2, 0 => ⟨0, 0, 1⟩
    | 2, 1 => ⟨0, 1, 0⟩
    | 2, 2 => ⟨0, 1, 1⟩
    | 2, 3 => ⟨0, 0, 1⟩
    | 2, 4 => ⟨1, 1, 0⟩

/-- `d^⊥ = 2` for `f8ExMatrix` (`forarxiv.tex:731`): `G.col 4 = α^2 • G.col 1`, so
`(0, α^2, 0, 0, 1) ∈ C^⊥` has weight `2`. -/
theorem f8Ex_dualDistance : dualDistance f8ExMatrix = 2 := by
  have hcol0 : ∀ j : Fin 5, f8ExMatrix.col j ≠ 0 := by
    intro j hj
    have h0 := congrArg F8.c0 (congrFun hj 0)
    have h1 := congrArg F8.c1 (congrFun hj 0)
    fin_cases j <;> cases h0 <;> cases h1
  have hge2 : 2 ≤ dualDistance f8ExMatrix :=
    two_le_dualDistance_of_col_ne_zero (by decide : 3 < 5) hcol0
  let x : Fin 5 → F8 := ![0, ⟨0, 0, 1⟩, 0, 0, 1]
  have hx_dual : x ∈ f8ExMatrix.generatedBy.euclideanDual := by
    rw [mem_euclideanDual_generatedBy_iff]
    dsimp only [x]
    funext r
    fin_cases r <;> rfl
  have hx_ne : x ≠ 0 := by
    intro h
    have h2 := congrArg F8.c2 (congrFun h 1)
    cases h2
  have hx_wt : hammingNorm x = 2 := by
    rw [hammingNorm_eq_computableWeight, computableWeight, Finset.card_filter, Fin.sum_univ_five]
    rfl
  have hle2 : dualDistance f8ExMatrix ≤ 2 :=
    hx_wt ▸ Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hx_dual hx_ne
  omega

/-- Parameterization of monic dual codewords (`x_5 = 1`) in `C_i^⊥` for `f8ExMatrix` in terms of
`(x_3, x_4) ∈ F_8 × F_8` (64 codewords). -/
def f8MonicDualParam (i : Fin 3) (p : F8 × F8) : Fin (5 + 1) → F8 :=
  let a2 : F8 := ⟨0, 0, 1⟩
  let a3 : F8 := ⟨1, 1, 0⟩
  let a4 : F8 := ⟨0, 1, 1⟩
  let a5 : F8 := ⟨1, 1, 1⟩
  let x3 := p.1
  let x4 := p.2
  let x0 := a5 * x3 + (if i = 0 then f8Alpha else if i = 2 then f8Alpha else 0)
  let x1 := f8Alpha * x3 + a2 * x4 +
    (if i = 0 then a4 else if i = 1 then a5 else f8Alpha)
  let x2 := a3 * x3 +
    (if i = 0 then a5 else if i = 1 then a2 else 1)
  ![x0, x1, x2, x3, x4, 1]

private lemma f8MonicDualParam_injective (i : Fin 3) :
    Function.Injective (f8MonicDualParam i) := by
  intro p₁ p₂ h
  exact Prod.ext (congrFun h 3) (congrFun h 4)

theorem mem_monicDual_f8_iff (i : Fin 3) (x : Fin (5 + 1) → F8) :
    (x ∈ (extendedGenMatrix f8ExMatrix i).generatedBy.euclideanDual ∧ x (Fin.last 5) = 1) ↔
      ∃ p : F8 × F8, f8MonicDualParam i p = x := by
  have ha1 : (⟨0, 1, 0⟩ : F8) = f8Alpha := rfl
  have ha2 : (⟨0, 0, 1⟩ : F8) = f8Alpha ^ 2 := rfl
  have ha3 : (⟨1, 1, 0⟩ : F8) = f8Alpha ^ 3 := rfl
  have ha4 : (⟨0, 1, 1⟩ : F8) = f8Alpha ^ 4 := rfl
  have ha5 : (⟨1, 1, 1⟩ : F8) = f8Alpha ^ 5 := rfl
  have ha6 : (⟨1, 0, 1⟩ : F8) = f8Alpha ^ 6 := rfl
  constructor
  · rintro ⟨hx, hx5⟩
    rw [mem_euclideanDual_extendedGenMatrix_iff] at hx
    refine ⟨(x 3, x 4), ?_⟩
    have hr0 :
        x 0 + f8Alpha * x 1 + f8Alpha ^ 4 * x 2 + f8Alpha * x 3 + f8Alpha ^ 3 * x 4 +
          (if i = 0 then (1 : F8) else 0) = 0 := by
      have h := congrFun hx 0
      rw [hx5] at h
      fin_cases i <;>
        simpa [f8ExMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
          Pi.single_apply, ha1, ha3, ha4] using h
    have hr1 :
        f8Alpha * x 0 + f8Alpha ^ 3 * x 1 + f8Alpha * x 2 + f8Alpha ^ 6 * x 3 +
          f8Alpha ^ 5 * x 4 + (if i = 1 then (1 : F8) else 0) = 0 := by
      have h := congrFun hx 1
      rw [hx5] at h
      fin_cases i <;>
        simpa [f8ExMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
          Pi.single_apply, ha1, ha3, ha5, ha6] using h
    have hr2 :
        f8Alpha ^ 2 * x 0 + f8Alpha * x 1 + f8Alpha ^ 4 * x 2 + f8Alpha ^ 2 * x 3 +
          f8Alpha ^ 3 * x 4 + (if i = 2 then (1 : F8) else 0) = 0 := by
      have h := congrFun hx 2
      rw [hx5] at h
      fin_cases i <;>
        simpa [f8ExMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
          Pi.single_apply, ha1, ha2, ha3, ha4] using h
    have hzero : ∀ a : F8, a + a = 0 := fun a ↦ by
      rcases a with ⟨c0, c1, c2⟩
      fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> rfl
    funext j
    fin_cases j
    · dsimp only [f8MonicDualParam, Matrix.cons_val_zero]
      rw [ha5]
      have hcomb :
          (f8Alpha + f8Alpha ^ 3) * x 0 + (f8Alpha ^ 2 + f8Alpha ^ 2) * x 1 +
            (f8Alpha ^ 5 + f8Alpha ^ 5) * x 2 + (f8Alpha ^ 2 + f8Alpha ^ 3) * x 3 +
            (f8Alpha ^ 4 + f8Alpha ^ 4) * x 4 +
            (f8Alpha * (if i = 0 then (1 : F8) else 0) +
              f8Alpha * (if i = 2 then (1 : F8) else 0)) = 0 := by
        calc _ = f8Alpha * (x 0 + f8Alpha * x 1 + f8Alpha ^ 4 * x 2 + f8Alpha * x 3 +
                  f8Alpha ^ 3 * x 4 + (if i = 0 then (1 : F8) else 0)) +
                f8Alpha * (f8Alpha ^ 2 * x 0 + f8Alpha * x 1 + f8Alpha ^ 4 * x 2 +
                  f8Alpha ^ 2 * x 3 + f8Alpha ^ 3 * x 4 + (if i = 2 then (1 : F8) else 0)) := by
                  ring
          _ = 0 := by rw [hr0, hr2]; simp
      have hc0 : f8Alpha + f8Alpha ^ 3 = 1 := rfl
      have hc1 : f8Alpha ^ 2 + f8Alpha ^ 2 = 0 := rfl
      have hc2 : f8Alpha ^ 5 + f8Alpha ^ 5 = 0 := rfl
      have hc3 : f8Alpha ^ 2 + f8Alpha ^ 3 = f8Alpha ^ 5 := rfl
      have hc4 : f8Alpha ^ 4 + f8Alpha ^ 4 = 0 := rfl
      have hci :
          f8Alpha * (if i = 0 then (1 : F8) else 0) +
            f8Alpha * (if i = 2 then (1 : F8) else 0) =
            if i = 0 then f8Alpha else if i = 2 then f8Alpha else 0 := by
        fin_cases i <;> rfl
      rw [hc0, hc1, hc2, hc3, hc4, hci] at hcomb
      simp only [one_mul, zero_mul, add_zero] at hcomb
      calc f8Alpha ^ 5 * x 3 + (if i = 0 then f8Alpha else if i = 2 then f8Alpha else 0)
          = (x 0 + x 0) +
              (f8Alpha ^ 5 * x 3 +
                (if i = 0 then f8Alpha else if i = 2 then f8Alpha else 0)) := by
              rw [hzero (x 0), zero_add]
        _ = x 0 + (x 0 + f8Alpha ^ 5 * x 3 +
              (if i = 0 then f8Alpha else if i = 2 then f8Alpha else 0)) := by ring
        _ = x 0 := by rw [hcomb, add_zero]
    · dsimp only [f8MonicDualParam, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [ha2, ha4, ha5]
      have hcomb :
          (f8Alpha ^ 4 + f8Alpha ^ 6 + f8Alpha ^ 3) * x 0 +
            (f8Alpha ^ 5 + f8Alpha ^ 8 + f8Alpha ^ 2) * x 1 +
            (f8Alpha ^ 8 + f8Alpha ^ 6 + f8Alpha ^ 5) * x 2 +
            (f8Alpha ^ 5 + f8Alpha ^ 11 + f8Alpha ^ 3) * x 3 +
            (f8Alpha ^ 7 + f8Alpha ^ 10 + f8Alpha ^ 4) * x 4 +
            (f8Alpha ^ 4 * (if i = 0 then (1 : F8) else 0) +
              f8Alpha ^ 5 * (if i = 1 then (1 : F8) else 0) +
              f8Alpha * (if i = 2 then (1 : F8) else 0)) = 0 := by
        calc _ = f8Alpha ^ 4 * (x 0 + f8Alpha * x 1 + f8Alpha ^ 4 * x 2 + f8Alpha * x 3 +
                  f8Alpha ^ 3 * x 4 + (if i = 0 then (1 : F8) else 0)) +
                f8Alpha ^ 5 * (f8Alpha * x 0 + f8Alpha ^ 3 * x 1 + f8Alpha * x 2 +
                  f8Alpha ^ 6 * x 3 + f8Alpha ^ 5 * x 4 + (if i = 1 then (1 : F8) else 0)) +
                f8Alpha * (f8Alpha ^ 2 * x 0 + f8Alpha * x 1 + f8Alpha ^ 4 * x 2 +
                  f8Alpha ^ 2 * x 3 + f8Alpha ^ 3 * x 4 + (if i = 2 then (1 : F8) else 0)) := by
                  ring
          _ = 0 := by rw [hr0, hr1, hr2]; simp
      have hc0 : f8Alpha ^ 4 + f8Alpha ^ 6 + f8Alpha ^ 3 = 0 := rfl
      have hc1 : f8Alpha ^ 5 + f8Alpha ^ 8 + f8Alpha ^ 2 = 1 := rfl
      have hc2 : f8Alpha ^ 8 + f8Alpha ^ 6 + f8Alpha ^ 5 = 0 := rfl
      have hc3 : f8Alpha ^ 5 + f8Alpha ^ 11 + f8Alpha ^ 3 = f8Alpha := rfl
      have hc4 : f8Alpha ^ 7 + f8Alpha ^ 10 + f8Alpha ^ 4 = f8Alpha ^ 2 := rfl
      have hci :
          f8Alpha ^ 4 * (if i = 0 then (1 : F8) else 0) +
            f8Alpha ^ 5 * (if i = 1 then (1 : F8) else 0) +
            f8Alpha * (if i = 2 then (1 : F8) else 0) =
            if i = 0 then f8Alpha ^ 4 else if i = 1 then f8Alpha ^ 5 else f8Alpha := by
        fin_cases i <;> rfl
      rw [hc0, hc1, hc2, hc3, hc4, hci] at hcomb
      simp only [one_mul, zero_mul, zero_add, add_zero] at hcomb
      calc f8Alpha * x 3 + f8Alpha ^ 2 * x 4 +
            (if i = 0 then f8Alpha ^ 4 else if i = 1 then f8Alpha ^ 5 else f8Alpha)
          = (x 1 + x 1) + (f8Alpha * x 3 + f8Alpha ^ 2 * x 4 +
              (if i = 0 then f8Alpha ^ 4 else if i = 1 then f8Alpha ^ 5 else f8Alpha)) := by
              rw [hzero (x 1), zero_add]
        _ = x 1 + (x 1 + f8Alpha * x 3 + f8Alpha ^ 2 * x 4 +
              (if i = 0 then f8Alpha ^ 4 else if i = 1 then f8Alpha ^ 5 else f8Alpha)) := by ring
        _ = x 1 := by rw [hcomb, add_zero]
    · dsimp only [f8MonicDualParam, Matrix.cons_val_two, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [ha3, ha5, ha2]
      have hcomb :
          (f8Alpha ^ 5 + f8Alpha ^ 3 + f8Alpha ^ 2) * x 0 +
            (f8Alpha ^ 6 + f8Alpha ^ 5 + f8Alpha) * x 1 +
            (f8Alpha ^ 9 + f8Alpha ^ 3 + f8Alpha ^ 4) * x 2 +
            (f8Alpha ^ 6 + f8Alpha ^ 8 + f8Alpha ^ 2) * x 3 +
            (f8Alpha ^ 8 + f8Alpha ^ 7 + f8Alpha ^ 3) * x 4 +
            (f8Alpha ^ 5 * (if i = 0 then (1 : F8) else 0) +
              f8Alpha ^ 2 * (if i = 1 then (1 : F8) else 0) +
              (if i = 2 then (1 : F8) else 0)) = 0 := by
        calc _ = f8Alpha ^ 5 * (x 0 + f8Alpha * x 1 + f8Alpha ^ 4 * x 2 + f8Alpha * x 3 +
                  f8Alpha ^ 3 * x 4 + (if i = 0 then (1 : F8) else 0)) +
                f8Alpha ^ 2 * (f8Alpha * x 0 + f8Alpha ^ 3 * x 1 + f8Alpha * x 2 +
                  f8Alpha ^ 6 * x 3 + f8Alpha ^ 5 * x 4 + (if i = 1 then (1 : F8) else 0)) +
                (f8Alpha ^ 2 * x 0 + f8Alpha * x 1 + f8Alpha ^ 4 * x 2 + f8Alpha ^ 2 * x 3 +
                  f8Alpha ^ 3 * x 4 + (if i = 2 then (1 : F8) else 0)) := by ring
          _ = 0 := by rw [hr0, hr1, hr2]; simp
      have hc0 : f8Alpha ^ 5 + f8Alpha ^ 3 + f8Alpha ^ 2 = 0 := rfl
      have hc1 : f8Alpha ^ 6 + f8Alpha ^ 5 + f8Alpha = 0 := rfl
      have hc2 : f8Alpha ^ 9 + f8Alpha ^ 3 + f8Alpha ^ 4 = 1 := rfl
      have hc3 : f8Alpha ^ 6 + f8Alpha ^ 8 + f8Alpha ^ 2 = f8Alpha ^ 3 := rfl
      have hc4 : f8Alpha ^ 8 + f8Alpha ^ 7 + f8Alpha ^ 3 = 0 := rfl
      have hci :
          f8Alpha ^ 5 * (if i = 0 then (1 : F8) else 0) +
            f8Alpha ^ 2 * (if i = 1 then (1 : F8) else 0) +
            (if i = 2 then (1 : F8) else 0) =
            if i = 0 then f8Alpha ^ 5 else if i = 1 then f8Alpha ^ 2 else 1 := by
        fin_cases i <;> rfl
      rw [hc0, hc1, hc2, hc3, hc4, hci] at hcomb
      simp only [one_mul, zero_mul, zero_add, add_zero] at hcomb
      calc f8Alpha ^ 3 * x 3 +
            (if i = 0 then f8Alpha ^ 5 else if i = 1 then f8Alpha ^ 2 else 1)
          = (x 2 + x 2) + (f8Alpha ^ 3 * x 3 +
              (if i = 0 then f8Alpha ^ 5 else if i = 1 then f8Alpha ^ 2 else 1)) := by
              rw [hzero (x 2), zero_add]
        _ = x 2 + (x 2 + f8Alpha ^ 3 * x 3 +
              (if i = 0 then f8Alpha ^ 5 else if i = 1 then f8Alpha ^ 2 else 1)) := by ring
        _ = x 2 := by rw [hcomb, add_zero]
    · rfl
    · rfl
    · exact hx5.symm
  · rintro ⟨p, rfl⟩
    refine ⟨?_, rfl⟩
    rw [mem_euclideanDual_extendedGenMatrix_iff]
    have hrow0 : ∀ v : Fin 6 → F8,
        (f8ExMatrix *ᵥ fun j ↦ v j.castSucc) 0 +
          v (Fin.last 5) • (Pi.single i (1 : F8) : Fin 3 → F8) 0 =
          v 0 + f8Alpha * v 1 + f8Alpha ^ 4 * v 2 + f8Alpha * v 3 + f8Alpha ^ 3 * v 4 +
            (if i = 0 then (1 : F8) else 0) * v 5 := by
      intro v
      fin_cases i <;>
        simp [f8ExMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five, ha1, ha3, ha4]
    have hrow1 : ∀ v : Fin 6 → F8,
        (f8ExMatrix *ᵥ fun j ↦ v j.castSucc) 1 +
          v (Fin.last 5) • (Pi.single i (1 : F8) : Fin 3 → F8) 1 =
          f8Alpha * v 0 + f8Alpha ^ 3 * v 1 + f8Alpha * v 2 + f8Alpha ^ 6 * v 3 +
            f8Alpha ^ 5 * v 4 + (if i = 1 then (1 : F8) else 0) * v 5 := by
      intro v
      fin_cases i <;>
        simp [f8ExMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five, ha1, ha3, ha5, ha6]
    have hrow2 : ∀ v : Fin 6 → F8,
        (f8ExMatrix *ᵥ fun j ↦ v j.castSucc) 2 +
          v (Fin.last 5) • (Pi.single i (1 : F8) : Fin 3 → F8) 2 =
          f8Alpha ^ 2 * v 0 + f8Alpha * v 1 + f8Alpha ^ 4 * v 2 + f8Alpha ^ 2 * v 3 +
            f8Alpha ^ 3 * v 4 + (if i = 2 then (1 : F8) else 0) * v 5 := by
      intro v
      fin_cases i <;>
        simp [f8ExMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five, ha1, ha2, ha3, ha4]
    have hp0 : f8MonicDualParam i p 0 =
        f8Alpha ^ 5 * p.1 + (if i = 0 then f8Alpha else if i = 2 then f8Alpha else 0) := by
      dsimp only [f8MonicDualParam]; rw [ha5]; rfl
    have hp1 : f8MonicDualParam i p 1 =
        f8Alpha * p.1 + f8Alpha ^ 2 * p.2 +
          (if i = 0 then f8Alpha ^ 4 else if i = 1 then f8Alpha ^ 5 else f8Alpha) := by
      dsimp only [f8MonicDualParam]; rw [ha2, ha4, ha5]; rfl
    have hp2 : f8MonicDualParam i p 2 =
        f8Alpha ^ 3 * p.1 +
          (if i = 0 then f8Alpha ^ 5 else if i = 1 then f8Alpha ^ 2 else 1) := by
      dsimp only [f8MonicDualParam]; rw [ha3, ha5, ha2]; rfl
    have hp3 : f8MonicDualParam i p 3 = p.1 := rfl
    have hp4 : f8MonicDualParam i p 4 = p.2 := rfl
    have hp5 : f8MonicDualParam i p 5 = 1 := rfl
    funext r
    fin_cases r <;> simp only [Pi.add_apply, Pi.smul_apply]
    · change (f8ExMatrix *ᵥ fun j ↦ f8MonicDualParam i p j.castSucc) 0 +
          f8MonicDualParam i p (Fin.last 5) • (Pi.single i (1 : F8) : Fin 3 → F8) 0 = 0
      rw [hrow0, hp0, hp1, hp2, hp3, hp4, hp5]
      have hc1 : f8Alpha ^ 5 + f8Alpha ^ 2 + f8Alpha ^ 7 + f8Alpha = 0 := rfl
      have hc2 : f8Alpha ^ 3 + f8Alpha ^ 3 = 0 := rfl
      have hc0 :
          (if i = 0 then f8Alpha else if i = 2 then f8Alpha else 0) +
            f8Alpha * (if i = 0 then f8Alpha ^ 4 else if i = 1 then f8Alpha ^ 5 else f8Alpha) +
            f8Alpha ^ 4 * (if i = 0 then f8Alpha ^ 5 else if i = 1 then f8Alpha ^ 2 else 1) +
            (if i = 0 then (1 : F8) else 0) * 1 = 0 := by
        fin_cases i <;> rfl
      calc _ = (f8Alpha ^ 5 + f8Alpha ^ 2 + f8Alpha ^ 7 + f8Alpha) * p.1 +
              (f8Alpha ^ 3 + f8Alpha ^ 3) * p.2 +
              ((if i = 0 then f8Alpha else if i = 2 then f8Alpha else 0) +
                f8Alpha *
                  (if i = 0 then f8Alpha ^ 4 else if i = 1 then f8Alpha ^ 5 else f8Alpha) +
                f8Alpha ^ 4 *
                  (if i = 0 then f8Alpha ^ 5 else if i = 1 then f8Alpha ^ 2 else 1) +
                (if i = 0 then (1 : F8) else 0) * 1) := by ring
        _ = 0 := by rw [hc1, hc2, hc0]; simp
    · change (f8ExMatrix *ᵥ fun j ↦ f8MonicDualParam i p j.castSucc) 1 +
          f8MonicDualParam i p (Fin.last 5) • (Pi.single i (1 : F8) : Fin 3 → F8) 1 = 0
      rw [hrow1, hp0, hp1, hp2, hp3, hp4, hp5]
      have hc1 : f8Alpha ^ 6 + f8Alpha ^ 4 + f8Alpha ^ 4 + f8Alpha ^ 6 = 0 := rfl
      have hc2 : f8Alpha ^ 5 + f8Alpha ^ 5 = 0 := rfl
      have hc0 :
          f8Alpha * (if i = 0 then f8Alpha else if i = 2 then f8Alpha else 0) +
            f8Alpha ^ 3 * (if i = 0 then f8Alpha ^ 4 else if i = 1 then f8Alpha ^ 5 else f8Alpha) +
            f8Alpha * (if i = 0 then f8Alpha ^ 5 else if i = 1 then f8Alpha ^ 2 else 1) +
            (if i = 1 then (1 : F8) else 0) * 1 = 0 := by
        fin_cases i <;> rfl
      calc _ = (f8Alpha ^ 6 + f8Alpha ^ 4 + f8Alpha ^ 4 + f8Alpha ^ 6) * p.1 +
              (f8Alpha ^ 5 + f8Alpha ^ 5) * p.2 +
              (f8Alpha * (if i = 0 then f8Alpha else if i = 2 then f8Alpha else 0) +
                f8Alpha ^ 3 *
                  (if i = 0 then f8Alpha ^ 4 else if i = 1 then f8Alpha ^ 5 else f8Alpha) +
                f8Alpha * (if i = 0 then f8Alpha ^ 5 else if i = 1 then f8Alpha ^ 2 else 1) +
                (if i = 1 then (1 : F8) else 0) * 1) := by ring
        _ = 0 := by rw [hc1, hc2, hc0]; simp
    · change (f8ExMatrix *ᵥ fun j ↦ f8MonicDualParam i p j.castSucc) 2 +
          f8MonicDualParam i p (Fin.last 5) • (Pi.single i (1 : F8) : Fin 3 → F8) 2 = 0
      rw [hrow2, hp0, hp1, hp2, hp3, hp4, hp5]
      have hc1 : f8Alpha ^ 7 + f8Alpha ^ 2 + f8Alpha ^ 7 + f8Alpha ^ 2 = 0 := rfl
      have hc2 : f8Alpha ^ 3 + f8Alpha ^ 3 = 0 := rfl
      have hc0 :
          f8Alpha ^ 2 * (if i = 0 then f8Alpha else if i = 2 then f8Alpha else 0) +
            f8Alpha * (if i = 0 then f8Alpha ^ 4 else if i = 1 then f8Alpha ^ 5 else f8Alpha) +
            f8Alpha ^ 4 * (if i = 0 then f8Alpha ^ 5 else if i = 1 then f8Alpha ^ 2 else 1) +
            (if i = 2 then (1 : F8) else 0) * 1 = 0 := by
        fin_cases i <;> rfl
      calc _ = (f8Alpha ^ 7 + f8Alpha ^ 2 + f8Alpha ^ 7 + f8Alpha ^ 2) * p.1 +
              (f8Alpha ^ 3 + f8Alpha ^ 3) * p.2 +
              (f8Alpha ^ 2 * (if i = 0 then f8Alpha else if i = 2 then f8Alpha else 0) +
                f8Alpha *
                  (if i = 0 then f8Alpha ^ 4 else if i = 1 then f8Alpha ^ 5 else f8Alpha) +
                f8Alpha ^ 4 *
                  (if i = 0 then f8Alpha ^ 5 else if i = 1 then f8Alpha ^ 2 else 1) +
                (if i = 2 then (1 : F8) else 0) * 1) := by ring
        _ = 0 := by rw [hc1, hc2, hc0]; simp

private def fin64ToF8Pair (m : Fin 64) : F8 × F8 :=
  (⟨(m.val % 2 : ℕ), ((m.val / 2) % 2 : ℕ), ((m.val / 4) % 2 : ℕ)⟩,
   ⟨((m.val / 8) % 2 : ℕ), ((m.val / 16) % 2 : ℕ), ((m.val / 32) % 2 : ℕ)⟩)

private lemma fin64ToF8Pair_bijective : Function.Bijective fin64ToF8Pair := by
  refine ⟨by decide, fun ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩ ↦ ?_⟩
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;>
    fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> decide

private def f8IsNonzero (a : F8) : ℕ :=
  if a.c0.val == 0 && a.c1.val == 0 && a.c2.val == 0 then 0 else 1

private def f8VecWeight (x : Fin 6 → F8) : ℕ :=
  f8IsNonzero (x 0) + f8IsNonzero (x 1) + f8IsNonzero (x 2) +
    f8IsNonzero (x 3) + f8IsNonzero (x 4) + f8IsNonzero (x 5)

private lemma computableWeight_f8_eq (x : Fin 6 → F8) :
    computableWeight x = f8VecWeight x := by
  have h1 : ∀ a : F8, (if a ≠ 0 then 1 else 0) = f8IsNonzero a := by
    rintro ⟨⟨_ | _ | _, _⟩, ⟨_ | _ | _, _⟩, ⟨_ | _ | _, _⟩⟩ <;> rfl
  rw [computableWeight, Finset.card_filter, Fin.sum_univ_six, f8VecWeight]
  simp only [h1]

private def f8WeightSet (i : Fin 3) : Finset ℕ :=
  if i = 2 then {4, 5, 6} else {3, 4, 5, 6}

private theorem f8_dualWeights_eq (i : Fin 3) :
    dualExtendedSupportWeights f8ExMatrix i = f8WeightSet i := by
  have hall : ∀ m : Fin 64,
      f8VecWeight (f8MonicDualParam i (fin64ToF8Pair m)) ∈ f8WeightSet i := by
    revert i; decide
  have hex : ∀ w ∈ f8WeightSet i,
      ∃ m : Fin 64, f8VecWeight (f8MonicDualParam i (fin64ToF8Pair m)) = w := by
    revert i; decide
  ext w
  rw [mem_dualExtendedSupportWeights_iff]
  constructor
  · rintro ⟨x, hx_dual, hx_last, rfl⟩
    let c : F8 := (x (Fin.last 5))⁻¹
    have hc0 : c ≠ 0 := inv_ne_zero hx_last
    have hy_dual : c • x ∈ (extendedGenMatrix f8ExMatrix i).generatedBy.euclideanDual :=
      Submodule.smul_mem _ c hx_dual
    have hy_last : (c • x) (Fin.last 5) = 1 := by
      dsimp only [c]
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hx_last]
    obtain ⟨p, hp⟩ := (mem_monicDual_f8_iff i (c • x)).mp ⟨hy_dual, hy_last⟩
    obtain ⟨m, rfl⟩ := fin64ToF8Pair_bijective.2 p
    rw [← hammingNorm_smul_ne_zero hc0 x, ← hp, hammingNorm_eq_computableWeight,
      computableWeight_f8_eq]
    exact hall m
  · intro hw
    obtain ⟨m, rfl⟩ := hex w hw
    obtain ⟨hx_dual, hx_last⟩ :=
      (mem_monicDual_f8_iff i (f8MonicDualParam i (fin64ToF8Pair m))).mpr ⟨_, rfl⟩
    refine ⟨f8MonicDualParam i (fin64ToF8Pair m), hx_dual, ?_,
      (hammingNorm_eq_computableWeight _).trans (computableWeight_f8_eq _)⟩
    rw [hx_last]
    exact one_ne_zero

/-- Parameter values in Example (lines 738–739) over `F_8`:
`δ_1^1 = 3, ω_1 = 1, δ_1^2 = 4`;
`δ_2^1 = 3, ω_2 = 2, δ_2^2 = 4`;
`δ_3^1 = 4, ω_3 = 7, δ_3^2 = 5`. -/
theorem f8Ex_params :
    (deltaOneParam f8ExMatrix 0 = 3 ∧ omegaParam f8ExMatrix 0 = 1 ∧
      deltaTwoParam f8ExMatrix 0 = 4) ∧
    (deltaOneParam f8ExMatrix 1 = 3 ∧ omegaParam f8ExMatrix 1 = 2 ∧
      deltaTwoParam f8ExMatrix 1 = 4) ∧
    (deltaOneParam f8ExMatrix 2 = 4 ∧ omegaParam f8ExMatrix 2 = 7 ∧
      deltaTwoParam f8ExMatrix 2 = 5) := by
  have hom_comp : ∀ i : Fin 3,
      omegaParam f8ExMatrix i =
        ((Finset.univ : Finset (Fin 64)).filter fun m ↦
          f8VecWeight (f8MonicDualParam i (fin64ToF8Pair m)) =
            deltaOneParam f8ExMatrix i).card := by
    intro i
    rw [omegaParam_eq_card_param f8ExMatrix i (fun m ↦ f8MonicDualParam i (fin64ToF8Pair m))
      (fun x ↦ ⟨fun h ↦ let ⟨p, hp⟩ := (mem_monicDual_f8_iff i x).mp h
        let ⟨m, hm⟩ := fin64ToF8Pair_bijective.2 p
        ⟨m, hm ▸ hp⟩, fun ⟨m, hm⟩ ↦ (mem_monicDual_f8_iff i x).mpr ⟨_, hm⟩⟩)
      ((f8MonicDualParam_injective i).comp fin64ToF8Pair_bijective.1)]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hammingNorm_eq_computableWeight, computableWeight_f8_eq]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [deltaOneParam_eq_min' f8ExMatrix 0 (f8WeightSet 0) (f8_dualWeights_eq 0) (by decide)]
    decide
  · rw [hom_comp 0,
      deltaOneParam_eq_min' f8ExMatrix 0 (f8WeightSet 0) (f8_dualWeights_eq 0) (by decide)]
    decide
  · rw [deltaTwoParam_eq_min'_filter f8ExMatrix 0 (f8WeightSet 0) (f8_dualWeights_eq 0) (by decide)]
    decide
  · rw [deltaOneParam_eq_min' f8ExMatrix 1 (f8WeightSet 1) (f8_dualWeights_eq 1) (by decide)]
    decide
  · rw [hom_comp 1,
      deltaOneParam_eq_min' f8ExMatrix 1 (f8WeightSet 1) (f8_dualWeights_eq 1) (by decide)]
    decide
  · rw [deltaTwoParam_eq_min'_filter f8ExMatrix 1 (f8WeightSet 1) (f8_dualWeights_eq 1) (by decide)]
    decide
  · rw [deltaOneParam_eq_min' f8ExMatrix 2 (f8WeightSet 2) (f8_dualWeights_eq 2) (by decide)]
    decide
  · rw [hom_comp 2,
      deltaOneParam_eq_min' f8ExMatrix 2 (f8WeightSet 2) (f8_dualWeights_eq 2) (by decide)]
    decide
  · rw [deltaTwoParam_eq_min'_filter f8ExMatrix 2 (f8WeightSet 2) (f8_dualWeights_eq 2) (by decide)]
    decide

/-- Second Dual Distance Bound for `f8ExMatrix` (`forarxiv.tex:742`, correcting the print typo
`3λ_1 + 3λ_3 + 4λ_3` to `3λ_1 + 3λ_2 + 4λ_3`). -/
theorem f8Ex_second_bound {R : RecoverySystem f8ExMatrix} {lam : Fin 3 → ℝ}
    (hlam : lam ∈ serviceRateRegionOfSystem R 1) :
    3 * lam 0 + 3 * lam 1 + 4 * lam 2 -
      min (lam 0) 1 - 2 * min (lam 1) 1 - 7 * min (lam 2) 1 ≤ 5 := by
  have hb := second_dual_distance_bound hlam
  obtain ⟨⟨hd01, ho0, hd02⟩, ⟨hd11, ho1, hd12⟩, ⟨hd21, ho2, hd22⟩⟩ := f8Ex_params
  rw [Fin.sum_univ_three] at hb
  simp only [hd01, ho0, hd02, hd11, ho1, hd12, hd21, ho2, hd22] at hb
  norm_num at hb ⊢
  linarith

end F8Example

section F7Example

local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The systematic `[5, 3]_7` generator matrix from Example (lines 791–795):
`G = [[1, 0, 0, 3, 5], [0, 1, 0, 0, 1], [0, 0, 1, 0, 3]]` over `F_7`. -/
def f7ExMatrix : Matrix (Fin 3) (Fin 5) (ZMod 7) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => 0
    | 0, 3 => 3
    | 0, 4 => 5
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 0
    | 1, 3 => 0
    | 1, 4 => 1
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => 1
    | 2, 3 => 0
    | 2, 4 => 3

/-- `f7ExMatrix` is systematic (`G = (I_3 | P)`). -/
theorem f7ExMatrix_isSystematic : IsSystematic (by decide : 3 ≤ 5) f7ExMatrix := by
  intro i
  ext r
  fin_cases i <;> fin_cases r <;> decide

private lemma f7ExMatrix_col_ne_zero (j : Fin 5) : f7ExMatrix.col j ≠ 0 := by
  intro hj
  have h0 : f7ExMatrix.col j 0 = 0 := congrFun hj 0
  have h1 : f7ExMatrix.col j 1 = 0 := congrFun hj 1
  revert j h0 h1; decide

/-- `d^⊥ = 2` for `f7ExMatrix` (`forarxiv.tex:796`): `(4, 0, 0, 1, 0) ∈ C^⊥` has weight `2`. -/
theorem f7Ex_dualDistance : dualDistance f7ExMatrix = 2 := by
  have hge2 : 2 ≤ dualDistance f7ExMatrix :=
    two_le_dualDistance_of_col_ne_zero (by decide : 3 < 5) f7ExMatrix_col_ne_zero
  let x : Fin 5 → ZMod 7 := ![4, 0, 0, 1, 0]
  have hx_dual : x ∈ f7ExMatrix.generatedBy.euclideanDual := by
    rw [mem_euclideanDual_generatedBy_iff]
    decide
  have hx_ne : x ≠ 0 := by decide
  have hx_wt : hammingNorm x = 2 := by decide
  have hle2 : dualDistance f7ExMatrix ≤ 2 :=
    hx_wt ▸ Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hx_dual hx_ne
  omega

/-- Parameterization of monic dual codewords (`x_5 = 1`) in `C_i^⊥` for `f7ExMatrix` in terms of
`(x_3, x_4) ∈ F_7 × F_7` (49 codewords). -/
def f7MonicDualParam (i : Fin 3) (p : ZMod 7 × ZMod 7) : Fin (5 + 1) → ZMod 7 :=
  let x3 := p.1
  let x4 := p.2
  let x0 := -(3 * x3 + 5 * x4 + (if i = 0 then 1 else 0))
  let x1 := -(x4 + (if i = 1 then 1 else 0))
  let x2 := -(3 * x4 + (if i = 2 then 1 else 0))
  ![x0, x1, x2, x3, x4, 1]

private lemma f7MonicDualParam_injective (i : Fin 3) :
    Function.Injective (f7MonicDualParam i) := by
  intro p₁ p₂ h
  exact Prod.ext (congrFun h 3) (congrFun h 4)

theorem mem_monicDual_f7_iff (i : Fin 3) (x : Fin (5 + 1) → ZMod 7) :
    (x ∈ (extendedGenMatrix f7ExMatrix i).generatedBy.euclideanDual ∧ x (Fin.last 5) = 1) ↔
      ∃ p : ZMod 7 × ZMod 7, f7MonicDualParam i p = x := by
  constructor
  · rintro ⟨hx, hx5⟩
    rw [mem_euclideanDual_extendedGenMatrix_iff] at hx
    refine ⟨(x 3, x 4), ?_⟩
    have hr0 : x 0 + 3 * x 3 + 5 * x 4 + (if i = 0 then (1 : ZMod 7) else 0) = 0 := by
      have h := congrFun hx 0
      rw [hx5] at h
      fin_cases i <;>
        simpa [f7ExMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
          Pi.single_apply] using h
    have hr1 : x 1 + x 4 + (if i = 1 then (1 : ZMod 7) else 0) = 0 := by
      have h := congrFun hx 1
      rw [hx5] at h
      fin_cases i <;>
        simpa [f7ExMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
          Pi.single_apply] using h
    have hr2 : x 2 + 3 * x 4 + (if i = 2 then (1 : ZMod 7) else 0) = 0 := by
      have h := congrFun hx 2
      rw [hx5] at h
      fin_cases i <;>
        simpa [f7ExMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
          Pi.single_apply] using h
    funext j
    fin_cases j
    · change -(3 * x 3 + 5 * x 4 + (if i = 0 then (1 : ZMod 7) else 0)) = x 0
      exact eq_of_sub_eq_zero (by linear_combination -hr0)
    · change -(x 4 + (if i = 1 then (1 : ZMod 7) else 0)) = x 1
      exact eq_of_sub_eq_zero (by linear_combination -hr1)
    · change -(3 * x 4 + (if i = 2 then (1 : ZMod 7) else 0)) = x 2
      exact eq_of_sub_eq_zero (by linear_combination -hr2)
    · rfl
    · rfl
    · exact hx5.symm
  · rintro ⟨p, rfl⟩
    refine ⟨?_, rfl⟩
    rw [mem_euclideanDual_generatedBy_iff]
    revert i p; decide

private def f7WeightSet (i : Fin 3) : Finset ℕ :=
  (Finset.univ : Finset (ZMod 7 × ZMod 7)).image (fun p ↦ computableWeight (f7MonicDualParam i p))

private theorem f7_dualWeights_eq (i : Fin 3) :
    dualExtendedSupportWeights f7ExMatrix i = f7WeightSet i := by
  ext w
  rw [mem_dualExtendedSupportWeights_iff, f7WeightSet, Finset.mem_image]
  constructor
  · rintro ⟨x, hx_dual, hx_last, rfl⟩
    let c : ZMod 7 := (x (Fin.last 5))⁻¹
    have hc0 : c ≠ 0 := inv_ne_zero hx_last
    have hy_dual : c • x ∈ (extendedGenMatrix f7ExMatrix i).generatedBy.euclideanDual :=
      Submodule.smul_mem _ c hx_dual
    have hy_last : (c • x) (Fin.last 5) = 1 := by
      dsimp only [c]
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hx_last]
    obtain ⟨p, hp⟩ := (mem_monicDual_f7_iff i (c • x)).mp ⟨hy_dual, hy_last⟩
    refine ⟨p, Finset.mem_univ p, ?_⟩
    rw [← hammingNorm_eq_computableWeight, hp, hammingNorm_smul_ne_zero hc0 x]
  · rintro ⟨p, _, rfl⟩
    obtain ⟨hx_dual, hx_last⟩ := (mem_monicDual_f7_iff i (f7MonicDualParam i p)).mpr ⟨p, rfl⟩
    refine ⟨f7MonicDualParam i p, hx_dual, ?_, hammingNorm_eq_computableWeight _⟩
    rw [hx_last]
    exact one_ne_zero

/-- Parameter values in Example (lines 811) over `F_7`:
`δ_1^1 = δ_2^1 = δ_3^1 = 2`, `ω_1 = 2, ω_2 = ω_3 = 1`, `δ_1^2 = 3, δ_2^2 = δ_3^2 = 4`. -/
theorem f7Ex_params :
    (deltaOneParam f7ExMatrix 0 = 2 ∧ omegaParam f7ExMatrix 0 = 2 ∧
      deltaTwoParam f7ExMatrix 0 = 3) ∧
    (deltaOneParam f7ExMatrix 1 = 2 ∧ omegaParam f7ExMatrix 1 = 1 ∧
      deltaTwoParam f7ExMatrix 1 = 4) ∧
    (deltaOneParam f7ExMatrix 2 = 2 ∧ omegaParam f7ExMatrix 2 = 1 ∧
      deltaTwoParam f7ExMatrix 2 = 4) := by
  have hom_comp : ∀ i : Fin 3,
      omegaParam f7ExMatrix i =
        ((Finset.univ : Finset (ZMod 7 × ZMod 7)).filter fun p ↦
          computableWeight (f7MonicDualParam i p) = deltaOneParam f7ExMatrix i).card := by
    intro i
    rw [omegaParam_eq_card_param f7ExMatrix i (f7MonicDualParam i)
      (mem_monicDual_f7_iff i) (f7MonicDualParam_injective i)]
    rfl
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [deltaOneParam_eq_min' f7ExMatrix 0 (f7WeightSet 0) (f7_dualWeights_eq 0) (by decide)]
    decide
  · rw [hom_comp 0,
      deltaOneParam_eq_min' f7ExMatrix 0 (f7WeightSet 0) (f7_dualWeights_eq 0) (by decide)]
    decide
  · rw [deltaTwoParam_eq_min'_filter f7ExMatrix 0 (f7WeightSet 0) (f7_dualWeights_eq 0) (by decide)]
    decide
  · rw [deltaOneParam_eq_min' f7ExMatrix 1 (f7WeightSet 1) (f7_dualWeights_eq 1) (by decide)]
    decide
  · rw [hom_comp 1,
      deltaOneParam_eq_min' f7ExMatrix 1 (f7WeightSet 1) (f7_dualWeights_eq 1) (by decide)]
    decide
  · rw [deltaTwoParam_eq_min'_filter f7ExMatrix 1 (f7WeightSet 1) (f7_dualWeights_eq 1) (by decide)]
    decide
  · rw [deltaOneParam_eq_min' f7ExMatrix 2 (f7WeightSet 2) (f7_dualWeights_eq 2) (by decide)]
    decide
  · rw [hom_comp 2,
      deltaOneParam_eq_min' f7ExMatrix 2 (f7WeightSet 2) (f7_dualWeights_eq 2) (by decide)]
    decide
  · rw [deltaTwoParam_eq_min'_filter f7ExMatrix 2 (f7WeightSet 2) (f7_dualWeights_eq 2) (by decide)]
    decide

/-- First and Second Dual Distance Bounds for `f7ExMatrix` (`forarxiv.tex:798, 801`). -/
theorem f7Ex_bounds {R : RecoverySystem f7ExMatrix} {lam : Fin 3 → ℝ}
    (hlam : lam ∈ serviceRateRegionOfSystem R 1) :
    (lam 0 + lam 1 + lam 2 ≤ 5) ∧
      (2 * lam 0 + 3 * lam 1 + 3 * lam 2 -
        2 * (min (lam 0) 1 + min (lam 1) 1 + min (lam 2) 1) ≤ 5) := by
  refine ⟨?_, ?_⟩
  · have h1 := first_dual_distance_bound (by decide : 3 < 5)
      f7ExMatrix_isSystematic f7ExMatrix_col_ne_zero hlam
    rw [f7Ex_dualDistance, Fin.sum_univ_three] at h1
    norm_num at h1
    have hid : ∀ x : ℝ, min x 1 + max 0 (x - 1) = x := fun x ↦ by
      rcases le_total x 1 with hx | hx
      · simp [min_eq_left hx, max_eq_left (sub_nonpos.mpr hx)]
      · simp [min_eq_right hx, max_eq_right (sub_nonneg.mpr hx)]
    have h0 := hid (lam 0)
    have h1' := hid (lam 1)
    have h2 := hid (lam 2)
    linarith
  · have h2 := second_dual_distance_bound hlam
    obtain ⟨⟨hd01, ho0, hd02⟩, ⟨hd11, ho1, hd12⟩, ⟨hd21, ho2, hd22⟩⟩ := f7Ex_params
    rw [Fin.sum_univ_three] at h2
    simp only [hd01, ho0, hd02, hd11, ho1, hd12, hd21, ho2, hd22] at h2
    norm_num at h2 ⊢
    linarith

/-- **Strict containment of the Second Dual Distance Bound inside the First Dual Distance Bound**
for `f7ExMatrix` (`forarxiv.tex:802-803`): on `ℝ_{\ge 0}^3`, the Second Dual Distance Bound
implies the First Dual Distance Bound, while `(0, 3, 0)` satisfies the First Dual Distance Bound
(`3 ≤ 5`) and violates the Second Dual Distance Bound (`7 > 5`). -/
theorem f7Ex_second_strictly_stronger :
    (∀ lam : Fin 3 → ℝ, (∀ i, 0 ≤ lam i) →
      2 * lam 0 + 3 * lam 1 + 3 * lam 2 -
        2 * (min (lam 0) 1 + min (lam 1) 1 + min (lam 2) 1) ≤ 5 →
      lam 0 + lam 1 + lam 2 ≤ 5) ∧
    ∃ lam : Fin 3 → ℝ, (∀ i, 0 ≤ lam i) ∧
      (lam 0 + lam 1 + lam 2 ≤ 5) ∧
      ¬ (2 * lam 0 + 3 * lam 1 + 3 * lam 2 -
        2 * (min (lam 0) 1 + min (lam 1) 1 + min (lam 2) 1) ≤ 5) := by
  refine ⟨fun lam hnonneg h2 ↦ ?_, ![0, 3, 0], fun i ↦ by fin_cases i <;> norm_num,
    by norm_num, by norm_num [min_eq_right]⟩
  have h0_le : min (lam 0) 1 ≤ 1 := min_le_right _ _
  have h1_le : min (lam 1) 1 ≤ 1 := min_le_right _ _
  have h2_le : min (lam 2) 1 ≤ 1 := min_le_right _ _
  have h1_le' : min (lam 1) 1 ≤ lam 1 := min_le_left _ _
  have h2_le' : min (lam 2) 1 ≤ lam 2 := min_le_left _ _
  linarith

end F7Example

end Papers.arxiv_2201_07503
