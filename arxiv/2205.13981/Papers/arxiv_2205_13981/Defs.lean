module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minjia Shi, Shukai Wang, Xiaoxiao Li,
   "$\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear codes: rank and kernel", arXiv:2205.13981 (v1),
   https://arxiv.org/abs/2205.13981. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import TauCeti.InformationTheory.Coding.Basic
public import PaperLib.InformationTheory.Coding.PrimePowerCodes

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Data.ZMod.MulCastHom

/-!
# Foundations for $\mathbb{Z}_p\mathbb{Z}_{p^2}$-Additive and -Linear Codes

Foundational definitions and preliminary invariants from Sections 1–2 of Minjia Shi, Shukai Wang,
and Xiaoxiao Li, *$\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear codes: rank and kernel*
(`arXiv:2205.13981v1`):

1. **Gray map and homogeneous metric**: the classical Gray map $\phi : \mathbb{Z}_{p^2} \to
   \mathbb{Z}_p^p$, the homogeneous weight $\mathrm{wt}_{\mathrm{hom}}$ and distance
   $d_{\mathrm{hom}}$, and the Hamming isometry property (`\cite{LS}`).
2. **$\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive and -linear codes**: `ZpZp2AdditiveCode`, the
   extended Gray map $\Phi$, `zpZp2LinearCode`, `codeSpan`, `codeRank`, `codeKernel`,
   `codeKernelDim`, and mixed permutation equivalence.
3. **Code type, generator bases, and duality**: `pTorsionSubgroup`, `pTorsionProjX`, `IsType`,
   parameter condition `(1)` (`SatisfiesTypeCond`), `IsGeneratorBasis`, `mixedInnerProd`,
   `dualCode`, and `zpZp2DualCode`.

## Main declarations

* `Papers.arxiv_2205_13981.grayMap`, `Papers.arxiv_2205_13981.homWeightElem`,
  `Papers.arxiv_2205_13981.homWeight`, `Papers.arxiv_2205_13981.homDist`,
  `Papers.arxiv_2205_13981.hammingDist_grayMap`,
  `Papers.arxiv_2205_13981.hammingDist_grayMap_word`.
* `Papers.arxiv_2205_13981.ZpZp2Word`, `Papers.arxiv_2205_13981.ZpZp2Image`,
  `Papers.arxiv_2205_13981.ZpZp2AdditiveCode`, `Papers.arxiv_2205_13981.extGrayMap`,
  `Papers.arxiv_2205_13981.zpZp2LinearCode`, `Papers.arxiv_2205_13981.IsZpZp2LinearCode`,
  `Papers.arxiv_2205_13981.IsLinearCodeSet`, `Papers.arxiv_2205_13981.codeSpan`,
  `Papers.arxiv_2205_13981.codeRank`, `Papers.arxiv_2205_13981.codeKernel`,
  `Papers.arxiv_2205_13981.codeKernelDim`.
* `Papers.arxiv_2205_13981.IsMixedPermEquiv`, `Papers.arxiv_2205_13981.pTorsionSubgroup`,
  `Papers.arxiv_2205_13981.pTorsionProjX`, `Papers.arxiv_2205_13981.IsType`,
  `Papers.arxiv_2205_13981.SatisfiesTypeCond`, `Papers.arxiv_2205_13981.IsGeneratorBasis`.
* `Papers.arxiv_2205_13981.mixedInnerProd`, `Papers.arxiv_2205_13981.dualCode`,
  `Papers.arxiv_2205_13981.zpZp2DualCode`.

## Source correspondence

* `main.tex` (`arXiv:2205.13981v1`):
  * Section 1 (lines 124–176): `grayMap`, `homWeightElem`, `homDist`, `extGrayMap`,
    `zpZp2LinearCode`, `codeSpan`, `codeRank`, `codeKernel`, `codeKernelDim`.
  * Section 2 (lines 196–263): `IsType`, `SatisfiesTypeCond`, `IsGeneratorBasis`,
    `IsMixedPermEquiv`, `mixedInnerProd`, `dualCode`, `zpZp2DualCode`.

## Formalization Notes

None for the declarations in this file.
-/

public section

namespace Papers.arxiv_2205_13981

open Finset

/-! ### 1. Classical Gray map and homogeneous metric on `ZMod (p ^ 2)` -/

section GrayMap

/-- The classical Gray map $\phi : \mathbb{Z}_{p^2} \to \mathbb{Z}_p^p$, mapping
$\theta = \theta'' p + \theta'$ ($\theta', \theta'' \in \{0, \dots, p-1\}$) to
$\theta''(1, \dots, 1) + \theta'(0, 1, \dots, p-1)$. -/
def grayMap (p : ℕ) (θ : ZMod (p ^ 2)) : Fin p → ZMod p :=
  fun j ↦ ((θ.val / p : ℕ) : ZMod p) + (j.1 : ZMod p) * ((θ.val % p : ℕ) : ZMod p)

/-- Definitional formula for `grayMap`. -/
theorem grayMap_def (p : ℕ) (θ : ZMod (p ^ 2)) :
    grayMap p θ = fun j ↦
      ((θ.val / p : ℕ) : ZMod p) + (j.1 : ZMod p) * ((θ.val % p : ℕ) : ZMod p) :=
  (rfl)

/-- Coordinatewise evaluation of `grayMap`. -/
@[simp, grind =]
theorem grayMap_apply (p : ℕ) (θ : ZMod (p ^ 2)) (j : Fin p) :
    grayMap p θ j = ((θ.val / p : ℕ) : ZMod p) + (j.1 : ZMod p) * ((θ.val % p : ℕ) : ZMod p) :=
  (rfl)

/-- `grayMap p 0 = 0`. -/
@[simp]
theorem grayMap_zero (p : ℕ) : grayMap p 0 = 0 := by
  ext j
  simp

/-- On a multiple `p * a` written `(a.cast : ZMod (p ^ 2)) * p`, `grayMap p` is the constant
vector `a`. -/
@[simp]
theorem grayMap_cast_mul {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    grayMap p ((a.cast : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = Function.const (Fin p) a := by
  have hp : p.Prime := Fact.out
  have hmul : p * p = p ^ 2 := (sq p).symm
  have hval : ((a.cast : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))).val = p * a.val := by
    rw [← ZMod.val_natCast_mul_val (k := p) hmul.symm a]
    congr 1
    rw [← ZMod.intCast_zmod_cast a]
    simp [mul_comm]
  ext j
  rw [grayMap_apply, hval, Nat.mul_div_right _ hp.pos, Nat.mul_mod_right, Nat.cast_zero,
    mul_zero, add_zero, ZMod.natCast_zmod_val, Function.const_apply]

/-- On a multiple `p * a` represented by `ZMod.primePowMulHom p 2 _ a`, `grayMap p` is the constant
vector `a`. -/
theorem grayMap_primePowMulHom {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    grayMap p (ZMod.primePowMulHom p 2 (by decide) a) = Function.const (Fin p) a := by
  rw [ZMod.primePowMulHom_apply, Nat.add_one_sub_one, pow_one, grayMap_cast_mul]

/-- For prime `p`, `grayMap p` is injective. -/
theorem grayMap_injective {p : ℕ} [Fact p.Prime] : Function.Injective (grayMap p) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  intro a b hab
  have h0 := congrFun hab ⟨0, hp.pos⟩
  have h1 := congrFun hab ⟨1, hp.one_lt⟩
  simp only [grayMap_apply, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at h0 h1
  have hquot : a.val / p = b.val / p := by
    have ha : a.val / p < p := Nat.div_lt_of_lt_mul (by simpa [sq] using a.val_lt)
    have hb : b.val / p < p := Nat.div_lt_of_lt_mul (by simpa [sq] using b.val_lt)
    have hval := congrArg ZMod.val h0
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  have hrem_zmod : ((a.val % p : ℕ) : ZMod p) = ((b.val % p : ℕ) : ZMod p) := by
    have h1' := h1
    rw [h0] at h1'
    exact add_left_cancel h1'
  have hrem : a.val % p = b.val % p := by
    have ha : a.val % p < p := Nat.mod_lt _ hp.pos
    have hb : b.val % p < p := Nat.mod_lt _ hp.pos
    have hval := congrArg ZMod.val hrem_zmod
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  apply ZMod.val_injective
  rw [← Nat.div_add_mod a.val p, ← Nat.div_add_mod b.val p, hquot, hrem]

/-- The homogeneous weight on $\mathbb{Z}_{p^2}$: $0$ at $0$, $p$ on $p\mathbb{Z}_{p^2} \setminus
\{0\}$, and $p - 1$ outside $p\mathbb{Z}_{p^2}$. -/
def homWeightElem (p : ℕ) (x : ZMod (p ^ 2)) : ℕ :=
  if x = 0 then 0 else if (p : ZMod (p ^ 2)) * x = 0 then p else p - 1

/-- Definitional unfolding of `homWeightElem`. -/
theorem homWeightElem_def (p : ℕ) (x : ZMod (p ^ 2)) :
    homWeightElem p x =
      if x = 0 then 0 else if (p : ZMod (p ^ 2)) * x = 0 then p else p - 1 :=
  (rfl)

@[simp]
theorem homWeightElem_zero (p : ℕ) : homWeightElem p 0 = 0 := by
  simp [homWeightElem_def]

/-- `homWeightElem p x = 0` iff `x = 0` when `2 ≤ p`. -/
@[simp]
theorem homWeightElem_eq_zero_iff {p : ℕ} (hp : 2 ≤ p) {x : ZMod (p ^ 2)} :
    homWeightElem p x = 0 ↔ x = 0 := by
  rw [homWeightElem_def]
  split_ifs with h0 hmul <;> simp [h0] <;> omega

/-- The homogeneous weight of a word in $\mathbb{Z}_{p^2}^\beta$. -/
def homWeight {p β : ℕ} (y : Fin β → ZMod (p ^ 2)) : ℕ :=
  ∑ i : Fin β, homWeightElem p (y i)

/-- Definitional unfolding of `homWeight`. -/
theorem homWeight_def {p β : ℕ} (y : Fin β → ZMod (p ^ 2)) :
    homWeight y = ∑ i : Fin β, homWeightElem p (y i) :=
  (rfl)

@[simp]
theorem homWeight_zero (p β : ℕ) : homWeight (0 : Fin β → ZMod (p ^ 2)) = 0 := by
  simp [homWeight_def]

/-- The homogeneous distance on $\mathbb{Z}_{p^2}^\beta$. -/
def homDist {p β : ℕ} (y₁ y₂ : Fin β → ZMod (p ^ 2)) : ℕ :=
  homWeight (y₁ - y₂)

/-- Definitional unfolding of `homDist`. -/
theorem homDist_def {p β : ℕ} (y₁ y₂ : Fin β → ZMod (p ^ 2)) :
    homDist y₁ y₂ = homWeight (y₁ - y₂) :=
  (rfl)

private lemma zmod_sq_mul_eq_zero_iff_mod_eq_zero {p : ℕ} [Fact p.Prime] (x : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * x = 0 ↔ x.val % p = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hplt : p < p ^ 2 := by nlinarith [hp.two_le]
  have hval : ((p : ZMod (p ^ 2)) * x).val = (p * x.val) % (p ^ 2) := by
    rw [ZMod.val_mul, ZMod.val_natCast_of_lt hplt]
  rw [← ZMod.val_eq_zero, hval]
  have heq : (p * x.val) % (p ^ 2) = p * (x.val % p) := by
    have hmul : ∀ k : ℕ, (p * k) % (p ^ 2) = p * (k % p) := fun k ↦ by
      rw [sq, Nat.mul_mod_mul_left]
    exact hmul x.val
  rw [heq, Nat.mul_eq_zero, or_iff_right hp.ne_zero]

private lemma natCast_mod_eq_natCast_val {p : ℕ} [Fact p.Prime] (x : ZMod (p ^ 2)) :
    ((x.val % p : ℕ) : ZMod p) = (x.val : ZMod p) := by
  have h := congrArg (Nat.cast (R := ZMod p)) (Nat.div_add_mod x.val p)
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add] at h
  exact h

private lemma card_filter_affine_zmod {p : ℕ} [Fact p.Prime] (a b : ZMod p) (hb : b ≠ 0) :
    #{j : Fin p | a + (j.1 : ZMod p) * b ≠ 0} = p - 1 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hbij : Function.Bijective (fun j : Fin p ↦ a + (j.1 : ZMod p) * b) := by
    have hinj : Function.Injective (fun j : Fin p ↦ a + (j.1 : ZMod p) * b) := by
      intro i j hij
      have h1 : (i.1 : ZMod p) * b = (j.1 : ZMod p) * b := add_left_cancel hij
      have h2 : (i.1 : ZMod p) = (j.1 : ZMod p) := mul_right_cancel₀ hb h1
      apply Fin.ext
      have hi := ZMod.val_natCast_of_lt i.isLt
      have hj := ZMod.val_natCast_of_lt j.isLt
      rw [← hi, ← hj, h2]
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩
  have hcompl : #{j : Fin p | a + (j.1 : ZMod p) * b = 0} = 1 := by
    rw [Finset.card_eq_one]
    obtain ⟨j₀, hj₀⟩ := hbij.surjective 0
    refine ⟨j₀, Finset.ext fun j ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj ↦ hbij.injective (hj.trans hj₀.symm), fun hj ↦ hj ▸ hj₀⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun j : Fin p ↦ a + (j.1 : ZMod p) * b ≠ 0)
  simp only [Finset.card_univ, Fintype.card_fin, not_not] at hsum
  rw [hcompl] at hsum
  omega

/-- Coordinatewise Gray map `grayMap p` is an isometry from $(\mathbb{Z}_{p^2}, d_{\mathrm{hom}})$
to $(\mathbb{Z}_p^p, d_H)$. -/
theorem hammingDist_grayMap {p : ℕ} [Fact p.Prime] (a b : ZMod (p ^ 2)) :
    hammingDist (grayMap p a) (grayMap p b) = homWeightElem p (a - b) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [hammingDist, Finset.card_filter, homWeightElem_def]
  set a₀ : ZMod p := ((a.val / p : ℕ) : ZMod p) - ((b.val / p : ℕ) : ZMod p)
  set b₀ : ZMod p := ((a.val % p : ℕ) : ZMod p) - ((b.val % p : ℕ) : ZMod p)
  have hsub_val : ∀ j : Fin p, (grayMap p a - grayMap p b) j = a₀ + (j.1 : ZMod p) * b₀ := by
    intro j
    simp only [Pi.sub_apply, grayMap_apply, a₀, b₀]
    ring
  have hb₀_iff : b₀ = 0 ↔ (p : ZMod (p ^ 2)) * (a - b) = 0 := by
    rw [zmod_sq_mul_eq_zero_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
    have hcast : ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p) (a - b) = b₀ := by
      rw [map_sub, ZMod.castHom_apply, ZMod.castHom_apply, ← ZMod.natCast_zmod_val a,
        ← ZMod.natCast_zmod_val b, ZMod.cast_natCast (dvd_pow_self p (by decide)),
        ZMod.cast_natCast (dvd_pow_self p (by decide)), ← natCast_mod_eq_natCast_val a,
        ← natCast_mod_eq_natCast_val b]
    have hzero : ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p) (a - b) = 0 ↔
        p ∣ (a - b).val := by
      rw [ZMod.castHom_apply]
      conv_lhs => rw [← ZMod.natCast_zmod_val (a - b)]
      rw [ZMod.cast_natCast (dvd_pow_self p (by decide)), ZMod.natCast_eq_zero_iff]
    rw [hcast] at hzero
    exact hzero
  split_ifs with hab hmul
  · have h_eq : a = b := sub_eq_zero.mp hab
    subst h_eq
    simp
  · have hb₀ : b₀ = 0 := hb₀_iff.mpr hmul
    have ha₀ : a₀ ≠ 0 := by
      intro ha0
      apply hab
      rw [sub_eq_zero]
      apply grayMap_injective
      ext j
      have h := hsub_val j
      rw [ha0, hb₀, mul_zero, add_zero, Pi.sub_apply, sub_eq_zero] at h
      exact h
    have hfilt : #{j : Fin p | grayMap p a j ≠ grayMap p b j} = p := by
      have huniv : ({j : Fin p | grayMap p a j ≠ grayMap p b j} : Finset (Fin p)) =
          Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [← sub_ne_zero]
        change (grayMap p a - grayMap p b) j ≠ 0
        rw [hsub_val j, hb₀, mul_zero, add_zero]
        exact ha₀
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    simpa only [Finset.card_filter] using hfilt
  · have hb₀ : b₀ ≠ 0 := fun h ↦ hmul (hb₀_iff.mp h)
    have hsum : (∑ j : Fin p, if grayMap p a j ≠ grayMap p b j then 1 else 0) =
        #{j : Fin p | a₀ + (j.1 : ZMod p) * b₀ ≠ 0} := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : (grayMap p a j ≠ grayMap p b j) ↔ (a₀ + (j.1 : ZMod p) * b₀ ≠ 0) := by
        rw [← sub_ne_zero]
        change (grayMap p a - grayMap p b) j ≠ 0 ↔ _
        rw [hsub_val j]
      simp only [hne]
    exact hsum.trans (card_filter_affine_zmod a₀ b₀ hb₀)

/-- Word-level Gray map isometry from $(\mathbb{Z}_{p^2}^\beta, d_{\mathrm{hom}})$ to
$(\mathbb{Z}_p^{p\beta}, d_H)$. -/
theorem hammingDist_grayMap_word {p β : ℕ} [Fact p.Prime] (y₁ y₂ : Fin β → ZMod (p ^ 2)) :
    hammingDist (fun jk : Fin β × Fin p ↦ grayMap p (y₁ jk.1) jk.2)
        (fun jk : Fin β × Fin p ↦ grayMap p (y₂ jk.1) jk.2) = homDist y₁ y₂ := by
  simp only [hammingDist, ne_eq, homDist_def, homWeight_def]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [Pi.sub_apply, ← hammingDist_grayMap (y₁ i) (y₂ i), hammingDist, Finset.card_filter]

end GrayMap

/-! ### 2. Mixed $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive and -linear codes, rank, kernel, type -/

section MixedCodes

/-- Ambient mixed word space $\mathbb{Z}_p^\alpha \times \mathbb{Z}_{p^2}^\beta$. -/
abbrev ZpZp2Word (p α β : ℕ) : Type :=
  (Fin α → ZMod p) × (Fin β → ZMod (p ^ 2))

/-- Ambient Gray-image coordinate type $\mathrm{Fin}\,\alpha \oplus (\mathrm{Fin}\,\beta \times
\mathrm{Fin}\,p)$ of size $\alpha + p\beta$. -/
abbrev ZpZp2Coord (p α β : ℕ) : Type :=
  Fin α ⊕ (Fin β × Fin p)

/-- Ambient Gray-image word space $\mathbb{Z}_p^{\alpha + p\beta}$. -/
abbrev ZpZp2Image (p α β : ℕ) : Type :=
  ZpZp2Coord p α β → ZMod p

/-- Canonical equivalence identifying `ZpZp2Coord p α β` with `Fin (α + p * β)`. -/
def coordEquivFin (p α β : ℕ) : ZpZp2Coord p α β ≃ Fin (α + p * β) :=
  (Equiv.sumCongr (Equiv.refl (Fin α)) (finProdFinEquiv.trans (finCongr (Nat.mul_comm β p)))).trans
    finSumFinEquiv

/-- A $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code of length $\alpha + \beta$: an additive
subgroup of $\mathbb{Z}_p^\alpha \times \mathbb{Z}_{p^2}^\beta$. -/
abbrev ZpZp2AdditiveCode (p α β : ℕ) : Type :=
  AddSubgroup (ZpZp2Word p α β)

/-- The extended Gray map $\Phi : \mathbb{Z}_p^\alpha \times \mathbb{Z}_{p^2}^\beta \to
\mathbb{Z}_p^{\alpha + p\beta}$. -/
def extGrayMap (p α β : ℕ) (w : ZpZp2Word p α β) : ZpZp2Image p α β :=
  Sum.elim w.1 (fun jk ↦ grayMap p (w.2 jk.1) jk.2)

/-- Definitional unfolding of `extGrayMap`. -/
theorem extGrayMap_def (p α β : ℕ) (w : ZpZp2Word p α β) :
    extGrayMap p α β w = Sum.elim w.1 (fun jk ↦ grayMap p (w.2 jk.1) jk.2) :=
  (rfl)

@[simp, grind =]
theorem extGrayMap_apply_inl (p α β : ℕ) (w : ZpZp2Word p α β) (i : Fin α) :
    extGrayMap p α β w (Sum.inl i) = w.1 i :=
  (rfl)

@[simp, grind =]
theorem extGrayMap_apply_inr (p α β : ℕ) (w : ZpZp2Word p α β) (j : Fin β) (k : Fin p) :
    extGrayMap p α β w (Sum.inr (j, k)) = grayMap p (w.2 j) k :=
  (rfl)

@[simp]
theorem extGrayMap_zero (p α β : ℕ) : extGrayMap p α β 0 = 0 := by
  ext x
  rcases x with i | ⟨j, k⟩ <;> simp

/-- For prime `p`, the extended Gray map $\Phi$ is injective. -/
theorem extGrayMap_injective {p α β : ℕ} [Fact p.Prime] :
    Function.Injective (extGrayMap p α β) := by
  intro u v huv
  ext i
  · exact congrFun huv (Sum.inl i)
  · apply grayMap_injective
    ext k
    exact congrFun huv (Sum.inr (i, k))

/-- Isometry property of the extended Gray map $\Phi$. -/
theorem hammingDist_extGrayMap {p α β : ℕ} [Fact p.Prime] (u v : ZpZp2Word p α β) :
    hammingDist (extGrayMap p α β u) (extGrayMap p α β v) =
      hammingDist u.1 v.1 + homDist u.2 v.2 := by
  simp only [hammingDist, ne_eq, homDist_def, homWeight_def]
  rw [Finset.card_filter, Fintype.sum_sum_type]
  congr 1
  · rw [Finset.card_filter]
    rfl
  · simp only [extGrayMap_def, Sum.elim_inr]
    rw [← homWeight_def, ← homDist_def, ← hammingDist_grayMap_word u.2 v.2, hammingDist,
      Finset.card_filter]

/-- The $\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear code $C = \Phi(\mathcal{C}) \subseteq
\mathbb{Z}_p^{\alpha + p\beta}$ associated to an additive code $\mathcal{C}$. -/
def zpZp2LinearCode {p α β : ℕ} (C : ZpZp2AdditiveCode p α β) : Set (ZpZp2Image p α β) :=
  extGrayMap p α β '' (C : Set (ZpZp2Word p α β))

/-- Definitional unfolding of `zpZp2LinearCode`. -/
theorem zpZp2LinearCode_def {p α β : ℕ} (C : ZpZp2AdditiveCode p α β) :
    zpZp2LinearCode C = extGrayMap p α β '' (C : Set (ZpZp2Word p α β)) :=
  (rfl)

@[simp, grind =]
theorem mem_zpZp2LinearCode_iff {p α β : ℕ} {C : ZpZp2AdditiveCode p α β}
    {x : ZpZp2Image p α β} :
    x ∈ zpZp2LinearCode C ↔ ∃ w ∈ C, extGrayMap p α β w = x :=
  Iff.rfl

theorem zero_mem_zpZp2LinearCode {p α β : ℕ} (C : ZpZp2AdditiveCode p α β) :
    0 ∈ zpZp2LinearCode C :=
  ⟨0, C.zero_mem, extGrayMap_zero p α β⟩

/-- A code $C \subseteq \mathbb{Z}_p^{\alpha + p\beta}$ is $\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear
if it is the Gray image $\Phi(\mathcal{C})$ of some $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive
code. -/
def IsZpZp2LinearCode {p α β : ℕ} (C : Set (ZpZp2Image p α β)) : Prop :=
  ∃ C₀ : ZpZp2AdditiveCode p α β, zpZp2LinearCode C₀ = C

theorem isZpZp2LinearCode_def {p α β : ℕ} (C : Set (ZpZp2Image p α β)) :
    IsZpZp2LinearCode C = ∃ C₀ : ZpZp2AdditiveCode p α β, zpZp2LinearCode C₀ = C :=
  (rfl)

/-- Predicate expressing that a subset $C \subseteq \mathbb{Z}_p^\iota$ is a $\mathbb{Z}_p$-linear
subspace. -/
def IsLinearCodeSet {p : ℕ} [Fact p.Prime] {ι : Type*} (C : Set (ι → ZMod p)) : Prop :=
  ∃ W : TauCeti.LinearCode (ZMod p) ι, (W : Set (ι → ZMod p)) = C

theorem isLinearCodeSet_def {p : ℕ} [Fact p.Prime] {ι : Type*} (C : Set (ι → ZMod p)) :
    IsLinearCodeSet C =
      ∃ W : TauCeti.LinearCode (ZMod p) ι, (W : Set (ι → ZMod p)) = C :=
  (rfl)

/-- The $\mathbb{Z}_p$-linear span $\langle C \rangle$ of a code $C \subseteq \mathbb{Z}_p^\iota$.
-/
def codeSpan {p : ℕ} [Fact p.Prime] {ι : Type*} (C : Set (ι → ZMod p)) :
    TauCeti.LinearCode (ZMod p) ι :=
  Submodule.span (ZMod p) C

theorem codeSpan_def {p : ℕ} [Fact p.Prime] {ι : Type*} (C : Set (ι → ZMod p)) :
    codeSpan C = Submodule.span (ZMod p) C :=
  (rfl)

/-- `C` is a $\mathbb{Z}_p$-linear code iff `C` equals its linear span `codeSpan C`. -/
theorem isLinearCodeSet_iff_eq_codeSpan {p : ℕ} [Fact p.Prime] {ι : Type*}
    (C : Set (ι → ZMod p)) :
    IsLinearCodeSet C ↔ (codeSpan C : Set (ι → ZMod p)) = C := by
  constructor
  · rintro ⟨W, rfl⟩
    simp [codeSpan_def]
  · intro h
    exact ⟨codeSpan C, h⟩

/-- The rank $\mathrm{rank}(C) = \dim_{\mathbb{Z}_p} \langle C \rangle$. -/
noncomputable def codeRank {p : ℕ} [Fact p.Prime] {ι : Type*} (C : Set (ι → ZMod p)) : ℕ :=
  Module.finrank (ZMod p) (codeSpan C)

theorem codeRank_def {p : ℕ} [Fact p.Prime] {ι : Type*} (C : Set (ι → ZMod p)) :
    codeRank C = Module.finrank (ZMod p) (codeSpan C) :=
  (rfl)

/-- Additive subgroup underlying the kernel $K(C) = \{\mathbf{x} \mid C + \mathbf{x} = C\}$. -/
def codeKernelAddSubgroup {p : ℕ} {ι : Type*} (C : Set (ι → ZMod p)) :
    AddSubgroup (ι → ZMod p) where
  carrier := {x | (fun c ↦ c + x) '' C = C}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (fun c ↦ c + (x + y)) '' C = C
    calc (fun c ↦ c + (x + y)) '' C
        = (fun c ↦ c + y) '' ((fun c ↦ c + x) '' C) := by
            rw [Set.image_image]
            congr 1
            funext c
            exact (add_assoc c x y).symm
      _ = C := by rw [hx, hy]
  neg_mem' {x} hx := by
    change (fun c ↦ c + (-x)) '' C = C
    calc (fun c ↦ c + (-x)) '' C
        = (fun c ↦ c + (-x)) '' ((fun c ↦ c + x) '' C) := by rw [hx]
      _ = C := by
          rw [Set.image_image]
          simp

/-- The kernel $K(C) = \{\mathbf{x} \in \mathbb{Z}_p^\iota \mid C + \mathbf{x} = C\}$ as a
$\mathbb{Z}_p$-linear code. -/
def codeKernel {p : ℕ} [Fact p.Prime] {ι : Type*} (C : Set (ι → ZMod p)) :
    TauCeti.LinearCode (ZMod p) ι :=
  AddSubgroup.toZModSubmodule p (codeKernelAddSubgroup C)

theorem codeKernel_def {p : ℕ} [Fact p.Prime] {ι : Type*} (C : Set (ι → ZMod p)) :
    codeKernel C = AddSubgroup.toZModSubmodule p (codeKernelAddSubgroup C) :=
  (rfl)

@[simp, grind =]
theorem mem_codeKernel_iff {p : ℕ} [Fact p.Prime] {ι : Type*} {C : Set (ι → ZMod p)}
    {x : ι → ZMod p} :
    x ∈ codeKernel C ↔ (fun c ↦ c + x) '' C = C :=
  Iff.rfl

/-- For finite coordinate index `ι`, `x ∈ codeKernel C` iff `∀ c ∈ C, c + x ∈ C`. -/
theorem mem_codeKernel_iff_forall_add_mem {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]
    {C : Set (ι → ZMod p)} {x : ι → ZMod p} :
    x ∈ codeKernel C ↔ ∀ c ∈ C, c + x ∈ C := by
  rw [mem_codeKernel_iff]
  constructor
  · intro h c hc
    rw [← h]
    exact ⟨c, hc, rfl⟩
  · intro h
    have hp : p.Prime := Fact.out
    have : NeZero p := ⟨hp.ne_zero⟩
    classical
    let _ := Fintype.ofFinite (ι → ZMod p)
    have hinj : Function.Injective (fun c : ι → ZMod p ↦ c + x) := add_left_injective x
    have hsub : (fun c ↦ c + x) '' C ⊆ C := by
      rintro _ ⟨c, hc, rfl⟩
      exact h c hc
    have hfinC : C.Finite := Set.toFinite C
    have hcard : hfinC.toFinset.card = ((hfinC.image (fun c ↦ c + x)).toFinset).card := by
      rw [← Finset.card_image_of_injective hfinC.toFinset hinj]
      congr 1
      ext y
      simp
    have hfin_eq : (hfinC.image (fun c ↦ c + x)).toFinset = hfinC.toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        simp only [Set.Finite.mem_toFinset] at hy ⊢
        exact hsub hy
      · exact le_of_eq hcard
    ext y
    simpa [Set.Finite.mem_toFinset] using congrArg (y ∈ ·) hfin_eq

/-- If `0 ∈ C`, then `K(C) ⊆ C`. -/
theorem codeKernel_subset_of_zero_mem {p : ℕ} [Fact p.Prime] {ι : Type*} {C : Set (ι → ZMod p)}
    (h0 : 0 ∈ C) :
    (codeKernel C : Set (ι → ZMod p)) ⊆ C := by
  intro x hx
  rw [SetLike.mem_coe, mem_codeKernel_iff] at hx
  rw [← hx]
  exact ⟨0, h0, zero_add x⟩

/-- When `0 ∈ C`, `K(C) = C` iff `C` is a $\mathbb{Z}_p$-linear code. -/
theorem codeKernel_eq_iff_isLinearCodeSet {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]
    {C : Set (ι → ZMod p)} (h0 : 0 ∈ C) :
    (codeKernel C : Set (ι → ZMod p)) = C ↔ IsLinearCodeSet C := by
  constructor
  · intro h
    exact ⟨codeKernel C, h⟩
  · rintro ⟨W, rfl⟩
    ext x
    rw [SetLike.mem_coe, mem_codeKernel_iff_forall_add_mem]
    constructor
    · intro h
      have hx := h 0 h0
      simpa using hx
    · intro hx c hc
      exact W.add_mem hc hx

/-- The kernel dimension $\ker(C) = \dim_{\mathbb{Z}_p} K(C)$. -/
noncomputable def codeKernelDim {p : ℕ} [Fact p.Prime] {ι : Type*} (C : Set (ι → ZMod p)) : ℕ :=
  Module.finrank (ZMod p) (codeKernel C)

theorem codeKernelDim_def {p : ℕ} [Fact p.Prime] {ι : Type*} (C : Set (ι → ZMod p)) :
    codeKernelDim C = Module.finrank (ZMod p) (codeKernel C) :=
  (rfl)

theorem codeKernelDim_le_codeRank {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]
    {C : Set (ι → ZMod p)} (h0 : 0 ∈ C) :
    codeKernelDim C ≤ codeRank C := by
  have hle : codeKernel C ≤ codeSpan C := by
    intro x hx
    exact Submodule.subset_span (codeKernel_subset_of_zero_mem h0 hx)
  exact Submodule.finrank_mono hle

/-- Reindexing a $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code by coordinate permutations on the
$X$- and $Y$-blocks separately. -/
def mixedReindex {p α β : ℕ} (C : ZpZp2AdditiveCode p α β)
    (eX : Equiv.Perm (Fin α)) (eY : Equiv.Perm (Fin β)) : ZpZp2AdditiveCode p α β :=
  C.map
    { toFun := fun w ↦ (w.1 ∘ eX, w.2 ∘ eY)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

@[simp]
theorem mem_mixedReindex_iff {p α β : ℕ} {C : ZpZp2AdditiveCode p α β}
    {eX : Equiv.Perm (Fin α)} {eY : Equiv.Perm (Fin β)} {w : ZpZp2Word p α β} :
    w ∈ mixedReindex C eX eY ↔ (w.1 ∘ eX.symm, w.2 ∘ eY.symm) ∈ C := by
  simp only [mixedReindex, AddSubgroup.mem_map, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  constructor
  · rintro ⟨u, hu, rfl⟩
    convert hu <;> ext i <;> simp
  · intro h
    refine ⟨(w.1 ∘ eX.symm, w.2 ∘ eY.symm), h, ?_⟩
    ext i <;> simp

/-- Mixed permutation equivalence between two $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive codes. -/
def IsMixedPermEquiv {p α β : ℕ} (C D : ZpZp2AdditiveCode p α β) : Prop :=
  ∃ (eX : Equiv.Perm (Fin α)) (eY : Equiv.Perm (Fin β)), mixedReindex C eX eY = D

theorem isMixedPermEquiv_def {p α β : ℕ} (C D : ZpZp2AdditiveCode p α β) :
    IsMixedPermEquiv C D =
      ∃ (eX : Equiv.Perm (Fin α)) (eY : Equiv.Perm (Fin β)), mixedReindex C eX eY = D :=
  (rfl)

theorem IsMixedPermEquiv.refl {p α β : ℕ} (C : ZpZp2AdditiveCode p α β) :
    IsMixedPermEquiv C C := by
  refine ⟨1, 1, ?_⟩
  ext w
  change w ∈ mixedReindex C 1 1 ↔ w ∈ C
  rw [mem_mixedReindex_iff]
  have h1 : (w.1 ∘ (1 : Equiv.Perm (Fin α)).symm, w.2 ∘ (1 : Equiv.Perm (Fin β)).symm) = w := by
    ext i <;> rfl
  rw [h1]

theorem IsMixedPermEquiv.symm {p α β : ℕ} {C D : ZpZp2AdditiveCode p α β}
    (h : IsMixedPermEquiv C D) : IsMixedPermEquiv D C := by
  obtain ⟨eX, eY, rfl⟩ := h
  refine ⟨eX.symm, eY.symm, ?_⟩
  ext w
  simp [mem_mixedReindex_iff, Function.comp_assoc]

theorem IsMixedPermEquiv.trans {p α β : ℕ} {C D E : ZpZp2AdditiveCode p α β}
    (h1 : IsMixedPermEquiv C D) (h2 : IsMixedPermEquiv D E) : IsMixedPermEquiv C E := by
  obtain ⟨eX1, eY1, rfl⟩ := h1
  obtain ⟨eX2, eY2, rfl⟩ := h2
  refine ⟨eX1 * eX2, eY1 * eY2, ?_⟩
  ext w
  simp [mem_mixedReindex_iff, Function.comp_assoc, Equiv.Perm.mul_def]

/-- Additive isomorphism between a code and its mixed reindexing. -/
def mixedReindexAddEquiv {p α β : ℕ} (C : ZpZp2AdditiveCode p α β)
    (eX : Equiv.Perm (Fin α)) (eY : Equiv.Perm (Fin β)) :
    C ≃+ mixedReindex C eX eY where
  toFun w := ⟨(w.1.1 ∘ eX, w.1.2 ∘ eY), by
    rw [mem_mixedReindex_iff]
    convert w.2 <;> ext i <;> simp⟩
  invFun w := ⟨(w.1.1 ∘ eX.symm, w.1.2 ∘ eY.symm), (mem_mixedReindex_iff).mp w.2⟩
  left_inv w := by ext i <;> simp
  right_inv w := by ext i <;> simp
  map_add' _ _ := rfl

/-- The image coordinate equivalence induced by `(eX, eY)`. -/
def imagePermEquiv {p α β : ℕ} (eX : Equiv.Perm (Fin α)) (eY : Equiv.Perm (Fin β)) :
    ZpZp2Coord p α β ≃ ZpZp2Coord p α β :=
  eX.sumCongr (eY.prodCongr (Equiv.refl (Fin p)))

theorem extGrayMap_mixedReindex {p α β : ℕ} (w : ZpZp2Word p α β)
    (eX : Equiv.Perm (Fin α)) (eY : Equiv.Perm (Fin β)) :
    extGrayMap p α β (w.1 ∘ eX, w.2 ∘ eY) =
      extGrayMap p α β w ∘ imagePermEquiv eX eY := by
  ext x
  rcases x with i | ⟨j, k⟩ <;> rfl

theorem zpZp2LinearCode_mixedReindex {p α β : ℕ} (C : ZpZp2AdditiveCode p α β)
    (eX : Equiv.Perm (Fin α)) (eY : Equiv.Perm (Fin β)) :
    zpZp2LinearCode (mixedReindex C eX eY) =
      (LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (imagePermEquiv eX eY)) ''
        zpZp2LinearCode C := by
  ext y
  simp only [mem_zpZp2LinearCode_iff, Set.mem_image, LinearEquiv.funCongrLeft_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_mixedReindex_iff] at hw
    refine ⟨extGrayMap p α β (w.1 ∘ eX.symm, w.2 ∘ eY.symm), ⟨_, hw, rfl⟩, ?_⟩
    ext x
    rcases x with i | ⟨j, k⟩ <;> simp [imagePermEquiv]
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨(w.1 ∘ eX, w.2 ∘ eY), ?_, ?_⟩
    · rw [mem_mixedReindex_iff]
      convert hw <;> ext i <;> simp
    · exact extGrayMap_mixedReindex w eX eY

/-- Mixed permutation equivalence preserves `codeRank`. -/
theorem IsMixedPermEquiv.codeRank_eq {p α β : ℕ} [Fact p.Prime] {C D : ZpZp2AdditiveCode p α β}
    (h : IsMixedPermEquiv C D) :
    codeRank (zpZp2LinearCode C) = codeRank (zpZp2LinearCode D) := by
  obtain ⟨eX, eY, rfl⟩ := h
  rw [zpZp2LinearCode_mixedReindex, codeRank_def, codeRank_def, codeSpan_def, codeSpan_def]
  set L := LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (imagePermEquiv (p := p) eX eY)
  have hspan : Submodule.span (ZMod p) (⇑L '' zpZp2LinearCode C) =
      (Submodule.span (ZMod p) (zpZp2LinearCode C)).map L.toLinearMap :=
    (Submodule.map_span L.toLinearMap (zpZp2LinearCode C)).symm
  rw [hspan]
  exact (L.submoduleMap (Submodule.span (ZMod p) (zpZp2LinearCode C))).finrank_eq

/-- Mixed permutation equivalence preserves `codeKernelDim`. -/
theorem IsMixedPermEquiv.codeKernelDim_eq {p α β : ℕ} [Fact p.Prime]
    {C D : ZpZp2AdditiveCode p α β} (h : IsMixedPermEquiv C D) :
    codeKernelDim (zpZp2LinearCode C) = codeKernelDim (zpZp2LinearCode D) := by
  obtain ⟨eX, eY, rfl⟩ := h
  rw [zpZp2LinearCode_mixedReindex, codeKernelDim_def, codeKernelDim_def]
  set L := LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (imagePermEquiv (p := p) eX eY)
  have hker : codeKernel (⇑L '' zpZp2LinearCode C) =
      (codeKernel (zpZp2LinearCode C)).map L.toLinearMap := by
    ext y
    rw [Submodule.mem_map_equiv, mem_codeKernel_iff, mem_codeKernel_iff]
    change (fun c ↦ c + y) '' (⇑L '' zpZp2LinearCode C) = ⇑L '' zpZp2LinearCode C ↔
      (fun d ↦ d + L.symm y) '' zpZp2LinearCode C = zpZp2LinearCode C
    have himg : (fun c ↦ c + y) '' (⇑L '' zpZp2LinearCode C) =
        ⇑L '' ((fun d ↦ d + L.symm y) '' zpZp2LinearCode C) := by
      rw [Set.image_image, Set.image_image]
      congr 1
      ext d
      simp [map_add]
    rw [himg]
    exact Set.image_eq_image L.injective
  rw [hker]
  exact (L.submoduleMap (codeKernel (zpZp2LinearCode C))).finrank_eq

end MixedCodes

/-! ### 3. Type parameters, condition `(1)`, generator bases, and duality -/

section TypeAndDuality

/-- The $p$-torsion subcode $\mathcal{C}_p = \{\mathbf{c} \in \mathcal{C} \mid p \mathbf{c} = 0\}$.
-/
def pTorsionSubgroup {p α β : ℕ} (C : ZpZp2AdditiveCode p α β) : ZpZp2AdditiveCode p α β :=
  (AddSubgroup.torsionBy C (p : ℤ)).map C.subtype

theorem pTorsionSubgroup_def {p α β : ℕ} (C : ZpZp2AdditiveCode p α β) :
    pTorsionSubgroup C = (AddSubgroup.torsionBy C (p : ℤ)).map C.subtype :=
  (rfl)

@[simp, grind =]
theorem mem_pTorsionSubgroup_iff {p α β : ℕ} {C : ZpZp2AdditiveCode p α β}
    {w : ZpZp2Word p α β} :
    w ∈ pTorsionSubgroup C ↔ w ∈ C ∧ p • w = 0 := by
  simp only [pTorsionSubgroup_def, AddSubgroup.mem_map, AddSubgroup.coe_subtype, Subtype.exists]
  constructor
  · rintro ⟨x, hxC, hpx, rfl⟩
    refine ⟨hxC, ?_⟩
    have h1 : p • (⟨x, hxC⟩ : C) = 0 := AddSubgroup.torsionBy.nsmul_iff.mp hpx
    exact congrArg Subtype.val h1
  · rintro ⟨hwC, hpw⟩
    exact ⟨w, hwC, AddSubgroup.torsionBy.nsmul_iff.mpr (Subtype.ext hpw), rfl⟩

/-- The punctured linear code $(\mathcal{C}_p)_X \le \mathbb{Z}_p^\alpha$. -/
def pTorsionProjX {p α β : ℕ} [Fact p.Prime] (C : ZpZp2AdditiveCode p α β) :
    TauCeti.LinearCode (ZMod p) (Fin α) :=
  AddSubgroup.toZModSubmodule p
    ((pTorsionSubgroup C).map (AddMonoidHom.fst (Fin α → ZMod p) (Fin β → ZMod (p ^ 2))))

theorem pTorsionProjX_def {p α β : ℕ} [Fact p.Prime] (C : ZpZp2AdditiveCode p α β) :
    pTorsionProjX C = AddSubgroup.toZModSubmodule p
      ((pTorsionSubgroup C).map (AddMonoidHom.fst (Fin α → ZMod p) (Fin β → ZMod (p ^ 2)))) :=
  (rfl)

@[simp, grind =]
theorem mem_pTorsionProjX_iff {p α β : ℕ} [Fact p.Prime] {C : ZpZp2AdditiveCode p α β}
    {x : Fin α → ZMod p} :
    x ∈ pTorsionProjX C ↔ ∃ y : Fin β → ZMod (p ^ 2), (x, y) ∈ pTorsionSubgroup C := by
  rw [pTorsionProjX_def, AddSubgroup.mem_toZModSubmodule, AddSubgroup.mem_map]
  constructor
  · rintro ⟨⟨x', y⟩, hxy, rfl⟩
    exact ⟨y, hxy⟩
  · rintro ⟨y, hxy⟩
    exact ⟨(x, y), hxy, rfl⟩

/-- An additive code $\mathcal{C} \le \mathbb{Z}_p^\alpha \times \mathbb{Z}_{p^2}^\beta$ has
type $(\alpha, \beta; \gamma, \delta; \kappa)$ when $\mathcal{C} \simeq_+ \mathbb{Z}_p^\gamma
\times \mathbb{Z}_{p^2}^\delta$ and $\dim_{\mathbb{Z}_p} (\mathcal{C}_p)_X = \kappa$. -/
def IsType {p α β : ℕ} [Fact p.Prime] (C : ZpZp2AdditiveCode p α β) (γ δ κ : ℕ) : Prop :=
  Nonempty (↥C ≃+ (Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2))) ∧
    Module.finrank (ZMod p) (pTorsionProjX C) = κ

theorem isType_def {p α β : ℕ} [Fact p.Prime] (C : ZpZp2AdditiveCode p α β) (γ δ κ : ℕ) :
    IsType C γ δ κ = (Nonempty (↥C ≃+ (Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2))) ∧
      Module.finrank (ZMod p) (pTorsionProjX C) = κ) :=
  (rfl)

@[simp]
theorem isType_iff {p α β : ℕ} [Fact p.Prime] {C : ZpZp2AdditiveCode p α β} {γ δ κ : ℕ} :
    IsType C γ δ κ ↔ Nonempty (↥C ≃+ (Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2))) ∧
      Module.finrank (ZMod p) (pTorsionProjX C) = κ :=
  Iff.rfl

/-- Parameter condition `(1)`: $\alpha + \beta > 0$, $0 < \delta + \gamma \le \beta + \kappa$, and
$\kappa \le \min(\alpha, \gamma)$. -/
def SatisfiesTypeCond (α β γ δ κ : ℕ) : Prop :=
  0 < α + β ∧ 0 < δ + γ ∧ δ + γ ≤ β + κ ∧ κ ≤ min α γ

theorem satisfiesTypeCond_def (α β γ δ κ : ℕ) :
    SatisfiesTypeCond α β γ δ κ =
      (0 < α + β ∧ 0 < δ + γ ∧ δ + γ ≤ β + κ ∧ κ ≤ min α γ) :=
  (rfl)

@[simp, grind =]
theorem satisfiesTypeCond_iff {α β γ δ κ : ℕ} :
    SatisfiesTypeCond α β γ δ κ ↔
      0 < α + β ∧ 0 < δ + γ ∧ δ + γ ≤ β + κ ∧ κ ≤ min α γ :=
  Iff.rfl

/-- Mixed permutation equivalence preserves `pTorsionProjX` dimension and `IsType`. -/
theorem IsMixedPermEquiv.isType_iff {p α β : ℕ} [Fact p.Prime]
    {C D : ZpZp2AdditiveCode p α β} (h : IsMixedPermEquiv C D) (γ δ κ : ℕ) :
    IsType C γ δ κ ↔ IsType D γ δ κ := by
  obtain ⟨eX, eY, rfl⟩ := h
  have hiso := mixedReindexAddEquiv C eX eY
  have heq : pTorsionProjX (mixedReindex C eX eY) =
      (pTorsionProjX C).map (LinearEquiv.funCongrLeft (ZMod p) (ZMod p) eX).toLinearMap := by
    ext x
    rw [Submodule.mem_map_equiv, mem_pTorsionProjX_iff, mem_pTorsionProjX_iff]
    constructor
    · rintro ⟨y, hy⟩
      rw [mem_pTorsionSubgroup_iff, mem_mixedReindex_iff] at hy
      refine ⟨y ∘ eY.symm, mem_pTorsionSubgroup_iff.mpr ⟨hy.1, ?_⟩⟩
      simp only [Prod.smul_mk, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, funext_iff,
        Pi.smul_apply, Pi.zero_apply] at hy ⊢
      exact ⟨fun _ ↦ by simp, fun j ↦ hy.2.2 (eY.symm j)⟩
    · rintro ⟨y, hy⟩
      rw [mem_pTorsionSubgroup_iff] at hy
      refine ⟨y ∘ eY, mem_pTorsionSubgroup_iff.mpr ⟨?_, ?_⟩⟩
      · rw [mem_mixedReindex_iff]
        convert hy.1 <;> ext i <;> simp
      · simp only [Prod.smul_mk, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, funext_iff,
          Pi.smul_apply, Pi.zero_apply] at hy ⊢
        exact ⟨fun _ ↦ by simp, fun j ↦ hy.2.2 (eY j)⟩
  have hfin : Module.finrank (ZMod p) (pTorsionProjX (mixedReindex C eX eY)) =
      Module.finrank (ZMod p) (pTorsionProjX C) := by
    rw [heq]
    exact ((LinearEquiv.funCongrLeft (ZMod p) (ZMod p) eX).submoduleMap
      (pTorsionProjX C)).finrank_eq.symm
  simp only [isType_def, hfin]
  constructor
  · rintro ⟨⟨e⟩, hk⟩
    exact ⟨⟨hiso.symm.trans e⟩, hk⟩
  · rintro ⟨⟨e⟩, hk⟩
    exact ⟨⟨hiso.trans e⟩, hk⟩

/-- Linear-combination evaluation of $\gamma$ rows `u` of order $p$ and $\delta$ rows `v` of
order $p^2$. -/
def evalGen {p α β γ δ : ℕ} (u : Fin γ → ZpZp2Word p α β) (v : Fin δ → ZpZp2Word p α β)
    (c : (Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2))) : ZpZp2Word p α β :=
  ∑ i, (c.1 i).val • u i + ∑ j, (c.2 j).val • v j

theorem evalGen_def {p α β γ δ : ℕ} (u : Fin γ → ZpZp2Word p α β) (v : Fin δ → ZpZp2Word p α β)
    (c : (Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2))) :
    evalGen u v c = ∑ i, (c.1 i).val • u i + ∑ j, (c.2 j).val • v j :=
  (rfl)

/-- Predicate stating that `u` (order $p$) and `v` (order $p^2$) form a generator matrix basis
of $\mathcal{C}$. -/
def IsGeneratorBasis {p α β γ δ : ℕ} (C : ZpZp2AdditiveCode p α β)
    (u : Fin γ → ZpZp2Word p α β) (v : Fin δ → ZpZp2Word p α β) : Prop :=
  (∀ i, addOrderOf (u i) = p) ∧ (∀ j, addOrderOf (v j) = p ^ 2) ∧
    Set.range (evalGen u v) = (C : Set (ZpZp2Word p α β)) ∧
    Function.Injective (evalGen u v)

theorem isGeneratorBasis_def {p α β γ δ : ℕ} (C : ZpZp2AdditiveCode p α β)
    (u : Fin γ → ZpZp2Word p α β) (v : Fin δ → ZpZp2Word p α β) :
    IsGeneratorBasis C u v = ((∀ i, addOrderOf (u i) = p) ∧ (∀ j, addOrderOf (v j) = p ^ 2) ∧
      Set.range (evalGen u v) = (C : Set (ZpZp2Word p α β)) ∧
      Function.Injective (evalGen u v)) :=
  (rfl)

/-- Mixed Euclidean inner product $\langle (\mathbf{v}_1|\mathbf{w}_1),
(\mathbf{v}_2|\mathbf{w}_2)\rangle = p\langle \mathbf{v}_1, \mathbf{v}_2\rangle +
\langle \mathbf{w}_1, \mathbf{w}_2\rangle \in \mathbb{Z}_{p^2}$. -/
def mixedInnerProd {p α β : ℕ} (w₁ w₂ : ZpZp2Word p α β) : ZMod (p ^ 2) :=
  ZMod.primePowMulHom p 2 (by decide) (w₁.1 ⬝ᵥ w₂.1) + w₁.2 ⬝ᵥ w₂.2

theorem mixedInnerProd_def {p α β : ℕ} (w₁ w₂ : ZpZp2Word p α β) :
    mixedInnerProd w₁ w₂ = ZMod.primePowMulHom p 2 (by decide) (w₁.1 ⬝ᵥ w₂.1) + w₁.2 ⬝ᵥ w₂.2 :=
  (rfl)

theorem mixedInnerProd_add_left {p α β : ℕ} (u v w : ZpZp2Word p α β) :
    mixedInnerProd (u + v) w = mixedInnerProd u w + mixedInnerProd v w := by
  simp only [mixedInnerProd_def, Prod.fst_add, Prod.snd_add, add_dotProduct, map_add]
  abel

theorem mixedInnerProd_neg_left {p α β : ℕ} (u w : ZpZp2Word p α β) :
    mixedInnerProd (-u) w = -mixedInnerProd u w := by
  simp only [mixedInnerProd_def, Prod.fst_neg, Prod.snd_neg, neg_dotProduct, map_neg]
  abel

/-- The $\mathbb{Z}_p\mathbb{Z}_{p^2}$-dual additive code $\mathcal{C}^\bot$. -/
def dualCode {p α β : ℕ} (C : ZpZp2AdditiveCode p α β) : ZpZp2AdditiveCode p α β where
  carrier := {z | ∀ c ∈ C, mixedInnerProd z c = 0}
  zero_mem' c _ := by simp [mixedInnerProd_def]
  add_mem' {x y} hx hy c hc := by
    rw [mixedInnerProd_add_left, hx c hc, hy c hc, add_zero]
  neg_mem' {x} hx c hc := by
    rw [mixedInnerProd_neg_left, hx c hc, neg_zero]

theorem dualCode_def {p α β : ℕ} (C : ZpZp2AdditiveCode p α β) :
    (dualCode C : Set (ZpZp2Word p α β)) = {z | ∀ c ∈ C, mixedInnerProd z c = 0} :=
  (rfl)

@[simp, grind =]
theorem mem_dualCode_iff {p α β : ℕ} {C : ZpZp2AdditiveCode p α β} {z : ZpZp2Word p α β} :
    z ∈ dualCode C ↔ ∀ c ∈ C, mixedInnerProd z c = 0 :=
  Iff.rfl

/-- The $\mathbb{Z}_p\mathbb{Z}_{p^2}$-dual code $C_\bot = \Phi(\mathcal{C}^\bot)$. -/
def zpZp2DualCode {p α β : ℕ} (C : ZpZp2AdditiveCode p α β) : Set (ZpZp2Image p α β) :=
  zpZp2LinearCode (dualCode C)

theorem zpZp2DualCode_def {p α β : ℕ} (C : ZpZp2AdditiveCode p α β) :
    zpZp2DualCode C = zpZp2LinearCode (dualCode C) :=
  (rfl)

end TypeAndDuality

end Papers.arxiv_2205_13981
