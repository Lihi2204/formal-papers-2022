module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Zhang, Giuseppe Mussardo, "Hidden
   Bethe states in a partially integrable model", arXiv:2205.03425 (v3),
   https://arxiv.org/abs/2205.03425v3, DOI: https://doi.org/10.1103/PhysRevB.106.134420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03425.DiscreteHelmholtz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Body Scar Subspace: Recurrence, Bethe Ansatz, and Spectral Gap

Formalization of Section III.B (`\label{sec:2bdy}`, lines 191–291) of Zhang and Mussardo
(`arXiv:2205.03425v3`), covering the $\{c_0^2, c_1, \dots, c_{L-2}\}$ two-particle scar sector
under standard Lean axioms.

## Mathematical conventions

- In `DiscreteHelmholtz`, `translationOp L N` acts on `scarBasisKet` by `(-1)^(L - 1)` when
  site `L - 1` is unoccupied and `(-1)^(L - 1) * (-1)^(n - 1)` when occupied
  (`translationOp_scarBasisKet`). Thus a shift-covariant two-body weight with `a (r + 1) s =
  t * a r s` ($t^L = 1$) and APBC `a r (L - r) = -a 0 r` is a `translationOp` eigenvector with
  eigenvalue `((-1 : ℂ) ^ (L - 1) * t)⁻¹`, where $((-1)^{L-1} t)^L = 1$.
- Real momentum parameters $\theta, \alpha, \theta_1, \theta_2 \in \mathbb{R}$ are used
  throughout (correcting the stray $i$ factor in `\eqref{eq:mom}` and line 261, the $N$-for-$L$
  labeling in lines 224, 259, 261, 281, and $t^s$ for $r_0^s$ in line 236).

## Source correspondence

- Source: `AFMXXZPRB2nd.tex` (`arXiv:2205.03425v3`),
  Section III.B (`\label{sec:2bdy}`, lines 191–291).
-/

public section

namespace Papers.arxiv_2205_03425

open scoped Real

/-! ### 1. Two-body coordinate transform, APBC, and translation eigenstates -/

/-- Ordered two-body configuration $\{r, r + s\} \in \mathrm{SiteConfig}\, L\, 2$ ($s > 0$,
$r + s < L$). -/
def twoSiteConfig (L r s : ℕ) (h : r + s < L) (hs : 0 < s) : SiteConfig L 2 :=
  OrderEmbedding.ofStrictMono (fun a : Fin 2 ↦ if a = 0 then ⟨r, by omega⟩ else ⟨r + s, h⟩)
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def])

/-- Defining formula for `twoSiteConfig`. -/
theorem twoSiteConfig_def (L r s : ℕ) (h : r + s < L) (hs : 0 < s) :
    (twoSiteConfig L r s h hs : Fin 2 → Fin L) =
      fun a ↦ if a = 0 then ⟨r, by omega⟩ else ⟨r + s, h⟩ := by rfl

@[simp] theorem twoSiteConfig_zero (L r s : ℕ) (h : r + s < L) (hs : 0 < s) :
    twoSiteConfig L r s h hs 0 = ⟨r, by omega⟩ := by rfl

@[simp] theorem twoSiteConfig_one (L r s : ℕ) (h : r + s < L) (hs : 0 < s) :
    twoSiteConfig L r s h hs 1 = ⟨r + s, h⟩ := by rfl

private lemma siteConfig_two_lt {L : ℕ} (I : SiteConfig L 2) : (I 0 : ℕ) < (I 1 : ℕ) :=
  I.strictMono (by decide : (0 : Fin 2) < 1)

private lemma eq_twoSiteConfig_of_range {L r s : ℕ} (h : r + s < L) (hs : 0 < s)
    (J : SiteConfig L 2)
    (hJ : ∀ x : Fin L, x ∈ Set.range J ↔ x = ⟨r, by omega⟩ ∨ x = ⟨r + s, h⟩) :
    J = twoSiteConfig L r s h hs := by
  rw [siteConfig_eq_iff_image_eq]; ext x
  simpa [Finset.mem_image, Fin.exists_fin_two, eq_comm] using hJ x

/-- Two-body distance-coordinate amplitude $a_r^{(s)} = w_{r, r+s}$. -/
def twoBodyAmp {L : ℕ} (w : SiteConfig L 2 → ℂ) (r s : ℕ) (h : r + s < L) (hs : 0 < s) : ℂ :=
  w (twoSiteConfig L r s h hs)

/-- Unfolded formula for `twoBodyAmp`. -/
theorem twoBodyAmp_def {L : ℕ} (w : SiteConfig L 2 → ℂ) (r s : ℕ) (h : r + s < L)
    (hs : 0 < s) : twoBodyAmp w r s h hs = w (twoSiteConfig L r s h hs) := by rfl

/-- Separated two-body weight $w(r, r + s) = t^r u(s)$ on `SiteConfig L 2`. -/
def twoBodySepWeight (L : ℕ) (t : ℂ) (u : ℕ → ℂ) (I : SiteConfig L 2) : ℂ :=
  t ^ (I 0 : ℕ) * u ((I 1 : ℕ) - (I 0 : ℕ))

/-- Defining formula for `twoBodySepWeight`. -/
theorem twoBodySepWeight_def (L : ℕ) (t : ℂ) (u : ℕ → ℂ) (I : SiteConfig L 2) :
    twoBodySepWeight L t u I = t ^ (I 0 : ℕ) * u ((I 1 : ℕ) - (I 0 : ℕ)) := by rfl

@[simp] theorem twoBodySepWeight_apply (L : ℕ) (t : ℂ) (u : ℕ → ℂ) (I : SiteConfig L 2) :
    twoBodySepWeight L t u I = t ^ (I 0 : ℕ) * u ((I 1 : ℕ) - (I 0 : ℕ)) := by rfl

@[simp] theorem twoBodyAmp_twoBodySepWeight (L : ℕ) (t : ℂ) (u : ℕ → ℂ) (r s : ℕ) (h : r + s < L)
    (hs : 0 < s) : twoBodyAmp (twoBodySepWeight L t u) r s h hs = t ^ r * u s := by
  simp [twoBodyAmp_def]

/-- Two-body translational shift symmetry $a_{r+1}^{(s)} = t a_r^{(s)}$ ($t^L = 1$) together
with anti-periodic boundary conditions `\eqref{eq:2apbc}`: $a_r^{(L - r)} = -a_0^{(r)}$. -/
def IsTwoBodyAPBC (L : ℕ) (a : ℤ → ℕ → ℂ) : Prop :=
  ∃ t : ℂ, t ^ L = 1 ∧ (∀ r : ℤ, ∀ s : ℕ, a (r + 1) s = t * a r s) ∧
    (∀ r : ℕ, 1 ≤ r → r < L → a (r : ℤ) (L - r) = -a 0 r)

/-- Unfolded characterization of `IsTwoBodyAPBC`. -/
theorem isTwoBodyAPBC_def (L : ℕ) (a : ℤ → ℕ → ℂ) :
    IsTwoBodyAPBC L a ↔ ∃ t : ℂ, t ^ L = 1 ∧ (∀ r : ℤ, ∀ s : ℕ, a (r + 1) s = t * a r s) ∧
      (∀ r : ℕ, 1 ≤ r → r < L → a (r : ℤ) (L - r) = -a 0 r) := Iff.rfl

/-- A separated sequence $a(r, s) = t^r u(s)$ satisfies `IsTwoBodyAPBC L a` whenever $t^L = 1$
and $u(L - r) = -(t^{-1})^r u(r)$ for $1 \le r < L$. -/
theorem isTwoBodyAPBC_of_sep {L : ℕ} (hL : 1 ≤ L) {t : ℂ} (ht : t ^ L = 1) (u : ℕ → ℂ)
    (hapbc : ∀ r : ℕ, 1 ≤ r → r < L → u (L - r) = -(t⁻¹) ^ r * u r) :
    IsTwoBodyAPBC L (fun r s ↦ t ^ r * u s) := by
  have ht0 : t ≠ 0 := by intro h0; subst h0; simp [zero_pow (by omega : L ≠ 0)] at ht
  refine ⟨t, ht, fun r s ↦ by dsimp only; rw [zpow_add₀ ht0, zpow_one]; ring,
    fun r hr1 hrL ↦ ?_⟩
  dsimp only; rw [zpow_natCast, hapbc r hr1 hrL, zpow_zero, one_mul]
  have h1 : t ^ r * (t⁻¹) ^ r = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht0, one_pow]
  linear_combination -(u r) * h1

/-- The effective shift multiplier $(-1)^{L-1} t$ satisfies $((-1)^{L-1} t)^L = 1$. -/
theorem neg_one_pow_sub_one_mul_pow (L : ℕ) (hL : 1 ≤ L) (t : ℂ) (ht : t ^ L = 1) :
    ((-1 : ℂ) ^ (L - 1) * t) ^ L = 1 := by
  rw [mul_pow, ht, mul_one, ← pow_mul]; refine Even.neg_one_pow ?_
  rcases Nat.even_or_odd L with h | ⟨k, rfl⟩
  · exact h.mul_left (L - 1)
  · exact ⟨k * (2 * k + 1), by simp; ring⟩

private lemma translateSiteConfig_bijective (L n : ℕ) [NeZero L] :
    Function.Bijective (translateSiteConfig (L := L) (n := n)) := by
  refine Function.Injective.bijective_of_finite fun I₁ I₂ h ↦ ?_
  rw [siteConfig_eq_iff_image_eq]; ext x
  have h1 := congrArg (fun J : SiteConfig L n ↦ x + 1 ∈ Set.range J) h
  simp only [mem_range_translateSiteConfig_iff, add_sub_cancel_right] at h1
  simpa [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using h1.to_iff

private lemma translateSiteConfig_two_notMem {L : ℕ} [NeZero L] (I : SiteConfig L 2)
    (hnot : (⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ : Fin L) ∉ Set.range I) :
    translateSiteConfig I = twoSiteConfig L ((I 0 : ℕ) + 1) ((I 1 : ℕ) - (I 0 : ℕ))
      (by have := siteConfig_two_lt I; have := (I 1).2
          have hne : (I 1 : ℕ) ≠ L - 1 := fun h ↦ hnot ⟨1, Fin.ext (by simpa using h)⟩; omega)
      (by have := siteConfig_two_lt I; omega) := by
  have hlt := siteConfig_two_lt I; have h1b := (I 1).2
  have hne1 : (I 1 : ℕ) ≠ L - 1 := fun h ↦ hnot ⟨1, Fin.ext (by simpa using h)⟩
  have h1L : (I 1 : ℕ) + 1 < L := by omega
  have h0L : (I 0 : ℕ) + 1 < L := by omega
  refine eq_twoSiteConfig_of_range _ _ _ fun x ↦ ?_
  rw [mem_range_translateSiteConfig_iff, Set.mem_range, Fin.exists_fin_two]
  have hs : ∀ a : Fin L, a = x - 1 ↔ x = a + 1 := fun a ↦ eq_comm.trans sub_eq_iff_eq_add
  simp_rw [hs, Fin.ext_iff, Fin.val_add_one_of_lt' h0L, Fin.val_add_one_of_lt' h1L]; omega

private lemma translateSiteConfig_two_mem {L : ℕ} [NeZero L] (I : SiteConfig L 2)
    (hmem : (⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ : Fin L) ∈ Set.range I) :
    translateSiteConfig I = twoSiteConfig L 0 ((I 0 : ℕ) + 1)
      (by rcases hmem with ⟨a, ha⟩; have hlt := siteConfig_two_lt I; have hb := (I 1).2
          fin_cases a
          · exfalso; dsimp at ha; rw [ha] at hlt; change L - 1 < (I 1 : ℕ) at hlt; omega
          · dsimp at ha; have : (I 0 : ℕ) < L - 1 := by simpa [ha] using hlt
            omega)
      (Nat.succ_pos _) := by
  have hlt := siteConfig_two_lt I; have h1b := (I 1).2
  have hI1 : I 1 = ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := by
    rcases hmem with ⟨a, ha⟩; fin_cases a
    · exfalso; dsimp at ha; rw [ha] at hlt; change L - 1 < (I 1 : ℕ) at hlt; omega
    · exact ha
  have h0L : (I 0 : ℕ) + 1 < L := by
    have : (I 0 : ℕ) < L - 1 := by simpa [hI1] using hlt
    omega
  refine eq_twoSiteConfig_of_range _ _ _ fun x ↦ ?_
  have hs : ∀ a : Fin L, a = x - 1 ↔ x = a + 1 := fun a ↦ eq_comm.trans sub_eq_iff_eq_add
  have hrange : I 0 = x - 1 ∨ I 1 = x - 1 ↔ x = I 0 + 1 ∨ x = 0 := by
    rw [hI1]; simp only [hs, fin_last_add_one_eq_zero]
  rw [mem_range_translateSiteConfig_iff, Set.mem_range, Fin.exists_fin_two, hrange]
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_add_one_of_lt' h0L, zero_add]; tauto

/-- Exact `translationOp` eigenstate identity `\eqref{eq:trans}` on `scarState colors w` for a
translation-covariant two-body weight satisfying APBC ($t^L = 1$). -/
theorem translationOp_scarState_twoBody {L N : ℕ} [NeZero L] (hL : 2 ≤ L)
    (colors : Fin ((L - 2) + 1) ↪ Fin N) (t : ℂ) (ht : t ^ L = 1) (a : ℤ → ℕ → ℂ)
    (hshift : ∀ r : ℤ, ∀ s : ℕ, a (r + 1) s = t * a r s)
    (hapbc : ∀ r : ℕ, 1 ≤ r → r < L → a (r : ℤ) (L - r) = -a 0 r)
    (w : SiteConfig L 2 → ℂ)
    (hw : ∀ I : SiteConfig L 2, w I = a (I 0 : ℕ) ((I 1 : ℕ) - (I 0 : ℕ))) :
    translationOp L N (scarState colors w) =
      (((-1 : ℂ) ^ (L - 1) * t)⁻¹) • scarState colors w := by
  have ht0 : t ≠ 0 := by intro h0; subst h0; simp [zero_pow (by omega : L ≠ 0)] at ht
  have hneg1 : ((-1 : ℂ) ^ (L - 1))⁻¹ = (-1 : ℂ) ^ (L - 1) := by rw [← inv_pow]; norm_num
  rw [scarState_def, map_sum, Finset.smul_sum]
  simp_rw [map_smul, translationOp_scarBasisKet, smul_smul]
  have hrhs : (∑ I : SiteConfig L 2, ((((-1 : ℂ) ^ (L - 1) * t)⁻¹) * w I) • scarBasisKet colors I) =
      ∑ I : SiteConfig L 2, ((((-1 : ℂ) ^ (L - 1) * t)⁻¹) * w (translateSiteConfig I)) •
        scarBasisKet colors (translateSiteConfig I) :=
    (Fintype.sum_bijective (translateSiteConfig (L := L) (n := 2))
      (translateSiteConfig_bijective L 2) _ _ fun _ ↦ rfl).symm
  rw [hrhs]; refine Finset.sum_congr rfl fun I _ ↦ ?_; congr 1
  by_cases hmem : (⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ : Fin L) ∈ Set.range I
  · have hI1 : I 1 = ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := by
      rcases hmem with ⟨k, hk⟩; fin_cases k
      · exfalso; dsimp at hk; have hlt := siteConfig_two_lt I; have := (I 1).2
        rw [hk] at hlt; change L - 1 < (I 1 : ℕ) at hlt; omega
      · exact hk
    have hrL : (I 0 : ℕ) + 1 < L := by
      have hlt := siteConfig_two_lt I; rw [hI1] at hlt; change (I 0 : ℕ) < L - 1 at hlt; omega
    have hstep := hshift ((I 0 : ℕ) : ℤ) (L - ((I 0 : ℕ) + 1))
    have hsub : L - ((I 0 : ℕ) + 1) = (I 1 : ℕ) - (I 0 : ℕ) := by
      have : (I 1 : ℕ) = L - 1 := congrArg Fin.val hI1; omega
    rw [show ((I 0 : ℕ) : ℤ) + 1 = (((I 0 : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring,
      hapbc ((I 0 : ℕ) + 1) (Nat.succ_pos _) hrL, hsub] at hstep
    have ha0 : a 0 ((I 0 : ℕ) + 1) = -t * a ((I 0 : ℕ) : ℤ) ((I 1 : ℕ) - (I 0 : ℕ)) := by
      linear_combination -hstep
    simp only [hmem, ↓reduceIte, hw, translateSiteConfig_two_mem I hmem, twoSiteConfig_zero,
      twoSiteConfig_one, CharP.cast_eq_zero, zero_add, tsub_zero, mul_inv_rev, hneg1,
      show (-1 : ℂ) ^ (2 - 1) = -1 by norm_num, ha0]
    field_simp [ht0]
  · have hsub : ((I 0 : ℕ) + 1 + ((I 1 : ℕ) - (I 0 : ℕ))) - ((I 0 : ℕ) + 1) =
        (I 1 : ℕ) - (I 0 : ℕ) := by omega
    have hcast : (((I 0 : ℕ) + 1 : ℕ) : ℤ) = ((I 0 : ℕ) : ℤ) + 1 := by push_cast; ring
    simp only [hmem, ↓reduceIte, hw, translateSiteConfig_two_notMem I hmem,
      twoSiteConfig_zero, twoSiteConfig_one, hsub, hcast, hshift, mul_inv_rev, hneg1]
    field_simp [ht0]

/-- Specialized `translationOp` eigenstate identity for `twoBodySepWeight L t u`. -/
theorem translationOp_scarState_twoBodySepWeight {L N : ℕ} [NeZero L] (hL : 2 ≤ L)
    (colors : Fin ((L - 2) + 1) ↪ Fin N) (t : ℂ) (ht : t ^ L = 1) (u : ℕ → ℂ)
    (hapbc : ∀ r : ℕ, 1 ≤ r → r < L → u (L - r) = -(t⁻¹) ^ r * u r) :
    translationOp L N (scarState colors (twoBodySepWeight L t u)) =
      (((-1 : ℂ) ^ (L - 1) * t)⁻¹) • scarState colors (twoBodySepWeight L t u) := by
  obtain ⟨t', _, hsh, hap⟩ := (isTwoBodyAPBC_def L (fun r s ↦ t ^ r * u s)).mp
    (isTwoBodyAPBC_of_sep (by omega) ht u hapbc)
  have ht0 : t ≠ 0 := by intro h0; subst h0; simp [zero_pow (by omega : L ≠ 0)] at ht
  exact translationOp_scarState_twoBody hL colors t ht (fun r s ↦ t ^ r * u s)
    (fun r s ↦ by rw [zpow_add₀ ht0, zpow_one]; ring)
    (fun r hr1 hrL ↦ by simpa using hap r hr1 hrL) (twoBodySepWeight L t u)
    (fun I ↦ by simp [zpow_natCast])

/-! ### 2. Two-body recurrence from `scarLaplacian` and `D = 0` impossibility -/

private lemma fin_sub_one_val {L : ℕ} [NeZero L] (x : Fin L) (hpos : 0 < (x : ℕ)) :
    ((x - 1 : Fin L) : ℕ) = (x : ℕ) - 1 := by
  have hid : x = (x - 1) + 1 := (sub_add_cancel x 1).symm
  have hltL : ((x - 1 : Fin L) : ℕ) + 1 < L := by
    by_contra hge
    have hjl : x - 1 = ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ :=
      Fin.ext (by have := (x - 1).2; change _ = L - 1; omega)
    rw [hjl, fin_last_add_one_eq_zero L] at hid
    exact Nat.ne_of_gt hpos (congrArg Fin.val hid)
  have hv := congrArg Fin.val hid; rw [Fin.val_add_one_of_lt' hltL] at hv; omega

private lemma bondTerm_two_eq {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (w : SiteConfig L 2 → ℂ) (F : ℕ → ℕ → ℂ)
    (hw : ∀ J : SiteConfig L 2, w J = F (J 0 : ℕ) (J 1 : ℕ)) (j : Fin L) (I : SiteConfig L 2)
    {a b : Fin L} (hab : (a : ℕ) < (b : ℕ))
    (hswap : Equiv.swap j (j + 1) (I 0) = a ∧ Equiv.swap j (j + 1) (I 1) = b ∨
      Equiv.swap j (j + 1) (I 0) = b ∧ Equiv.swap j (j + 1) (I 1) = a) :
    bondPhase hL 2 j * w (bondSwapConfig j I) =
      (if j = ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ then (-1 : ℂ) else 1) *
        F (a : ℕ) (b : ℕ) := by
  have hlt := siteConfig_two_lt (bondSwapConfig j I)
  have hJ : ∀ x : Fin L, x ∈ Set.range (bondSwapConfig j I) ↔ (x : ℕ) = a ∨ (x : ℕ) = b := by
    intro x; rw [mem_range_bondSwapConfig_iff, Set.mem_range, Fin.exists_fin_two]
    have heq : ∀ y : Fin L, y = Equiv.swap j (j + 1) x ↔ x = Equiv.swap j (j + 1) y := fun y ↦
      ⟨fun h ↦ by rw [h, Equiv.swap_apply_self], fun h ↦ by rw [h, Equiv.swap_apply_self]⟩
    rw [heq (I 0), heq (I 1)]
    rcases hswap with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, Fin.ext_iff, or_comm]
  have h01 : (bondSwapConfig j I 0 : ℕ) = (a : ℕ) ∧ (bondSwapConfig j I 1 : ℕ) = (b : ℕ) := by
    rcases (hJ (bondSwapConfig j I 0)).mp ⟨0, rfl⟩ with h0 | h0 <;>
      rcases (hJ (bondSwapConfig j I 1)).mp ⟨1, rfl⟩ with h1 | h1 <;> omega
  rw [hw, h01.1, h01.2, bondPhase_def]; simp only [show (-1 : ℂ) ^ (2 - 1) = -1 by norm_num]

private lemma scarLaplacian_two_of_fn {L : ℕ} [NeZero L] (hL : 2 ≤ L) (Δ : ℝ)
    (w : SiteConfig L 2 → ℂ) (F : ℕ → ℕ → ℂ)
    (hw : ∀ J : SiteConfig L 2, w J = F (J 0 : ℕ) (J 1 : ℕ)) (I : SiteConfig L 2) :
    scarLaplacian hL Δ w I =
      (if ¬((I 0 : ℕ) = 0 ∧ (I 1 : ℕ) = L - 1) then
        (if 0 < (I 0 : ℕ) then F ((I 0 : ℕ) - 1) (I 1 : ℕ) else -F (I 1 : ℕ) (L - 1)) +
        (if (I 1 : ℕ) + 1 < L then F (I 0 : ℕ) ((I 1 : ℕ) + 1) else -F 0 (I 0 : ℕ)) -
        2 * w I else 0) +
      (if (I 1 : ℕ) ≠ (I 0 : ℕ) + 1 then
        F ((I 0 : ℕ) + 1) (I 1 : ℕ) + F (I 0 : ℕ) ((I 1 : ℕ) - 1) - 2 * w I else 0) -
      (((if (I 1 : ℕ) = (I 0 : ℕ) + 1 then (1 : ℂ) else 0) +
        (if (I 0 : ℕ) = 0 ∧ (I 1 : ℕ) = L - 1 then (1 : ℂ) else 0))) *
        (2 + 2 * (Δ : ℂ)) * w I := by
  classical
  have hlt := siteConfig_two_lt I; have h1b := (I 1).2
  have hne01 := I.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  have h01_eq : I 0 + 1 = I 1 ↔ (I 1 : ℕ) = (I 0 : ℕ) + 1 := by
    rw [Fin.ext_iff, Fin.val_add_one_of_lt' (by omega : (I 0 : ℕ) + 1 < L)]; omega
  have h10_eq : I 1 + 1 = I 0 ↔ (I 0 : ℕ) = 0 ∧ (I 1 : ℕ) = L - 1 := by
    by_cases hlast : (I 1 : ℕ) + 1 = L
    · have hI1 : I 1 = ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ :=
        Fin.ext (by change (I 1 : ℕ) = L - 1; omega)
      rw [hI1, fin_last_add_one_eq_zero L, Fin.ext_iff, Fin.val_zero]; omega
    · rw [Fin.ext_iff, Fin.val_add_one_of_lt' (by omega)]; omega
  have himg : Finset.univ.image I = ({I 0, I 1} : Finset (Fin L)) := by
    ext x; simp [Fin.exists_fin_two, eq_comm]
  have h01_iff : I 0 + 1 ∈ Set.range I ↔ I 0 + 1 = I 1 := by
    rw [Set.mem_range, Fin.exists_fin_two]
    exact ⟨fun h ↦ h.elim (fun h ↦ absurd h (fin_ne_add_one_of_two_le hL _)) Eq.symm,
      fun h ↦ Or.inr h.symm⟩
  have h10_iff : I 1 + 1 ∈ Set.range I ↔ I 1 + 1 = I 0 := by
    rw [Set.mem_range, Fin.exists_fin_two]
    exact ⟨fun h ↦ h.elim Eq.symm (fun h ↦ absurd h (fin_ne_add_one_of_two_le hL _)),
      fun h ↦ Or.inl h.symm⟩
  have h0m_iff : I 0 - 1 ∈ Set.range I ↔ I 1 + 1 = I 0 := by
    rw [Set.mem_range, Fin.exists_fin_two]
    exact ⟨fun h ↦ h.elim (fun h ↦ absurd (by rw [sub_add_cancel]; exact h.symm)
      (fin_ne_add_one_of_two_le hL _)) (fun h ↦ (sub_eq_iff_eq_add.mp h.symm).symm),
      fun h ↦ Or.inr (eq_sub_of_add_eq h)⟩
  have h1m_iff : I 1 - 1 ∈ Set.range I ↔ I 0 + 1 = I 1 := by
    rw [Set.mem_range, Fin.exists_fin_two]
    exact ⟨fun h ↦ h.elim (fun h ↦ (sub_eq_iff_eq_add.mp h.symm).symm)
      (fun h ↦ absurd (by rw [sub_add_cancel]; exact h.symm) (fin_ne_add_one_of_two_le hL _)),
      fun h ↦ Or.inl (eq_sub_of_add_eq h)⟩
  rw [scarLaplacian_eq_endpoint_sum, himg, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_pair hne01, Finset.sum_pair hne01]
  have hcard : (({I 0, I 1} : Finset (Fin L)).filter (fun j : Fin L ↦ j + 1 ∈ Set.range I)).card =
      (if I 0 + 1 = I 1 then 1 else 0) + (if I 1 + 1 = I 0 then 1 else 0) := by
    rw [Finset.card_filter, Finset.sum_pair hne01]; simp_rw [h01_iff, h10_iff]
  simp_rw [hcard, h0m_iff, h1m_iff, h01_iff, h10_iff]; push_cast
  have hl0 : I 1 + 1 ≠ I 0 → bondPhase hL 2 (I 0 - 1) * w (bondSwapConfig (I 0 - 1) I) =
      if 0 < (I 0 : ℕ) then F ((I 0 : ℕ) - 1) (I 1 : ℕ) else -F (I 1 : ℕ) (L - 1) := fun h10 ↦ by
    by_cases hpos : 0 < (I 0 : ℕ)
    · have hsub := fin_sub_one_val (I 0) hpos
      have hneL : I 0 - 1 ≠ ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; rw [hsub] at hv; change _ = L - 1 at hv; omega
      have hs1 : Equiv.swap (I 0 - 1) ((I 0 - 1) + 1) (I 1) = I 1 := by
        rw [sub_add_cancel]; exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ by
          have hv := congrArg Fin.val h; rw [hsub] at hv; omega) (I.injective.ne (by decide)).symm
      rw [bondTerm_two_eq hL w F hw (I 0 - 1) I (a := I 0 - 1) (b := I 1) (by rw [hsub]; omega)
        (Or.inl ⟨by rw [sub_add_cancel]; exact Equiv.swap_apply_right _ _, hs1⟩), hsub]
      simp [hpos, hneL]
    · have hI0 : I 0 = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      have hsub : I 0 - 1 = ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := by
        rw [hI0]; exact (eq_sub_of_add_eq (fin_last_add_one_eq_zero L)).symm
      have hne1 : I 1 ≠ ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := fun h ↦
        h10 (by rw [h, hI0, fin_last_add_one_eq_zero])
      have h1lt : (I 1 : ℕ) < ((⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ : Fin L) : ℕ) := by
        have : (I 1 : ℕ) ≠ L - 1 := fun h ↦ hne1 (Fin.ext h); change _ < L - 1; omega
      have hs0 : Equiv.swap (I 0 - 1) ((I 0 - 1) + 1) (I 0) =
          ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := by
        rw [sub_add_cancel, hsub]; exact Equiv.swap_apply_right _ _
      have hs1 : Equiv.swap (I 0 - 1) ((I 0 - 1) + 1) (I 1) = I 1 := by
        rw [sub_add_cancel, hsub]
        exact Equiv.swap_apply_of_ne_of_ne hne1 (I.injective.ne (by decide)).symm
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hpos,
        bondTerm_two_eq hL w F hw (I 0 - 1) I h1lt (Or.inr ⟨hs0, hs1⟩), hsub]
      simp
  have hr1 : I 1 + 1 ≠ I 0 → bondPhase hL 2 (I 1) * w (bondSwapConfig (I 1) I) =
      if (I 1 : ℕ) + 1 < L then F (I 0 : ℕ) ((I 1 : ℕ) + 1) else -F 0 (I 0 : ℕ) := fun h10 ↦ by
    by_cases hltL : (I 1 : ℕ) + 1 < L
    · have hneL : I 1 ≠ ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := fun h ↦ by
        have hv := congrArg Fin.val h; change (I 1 : ℕ) = L - 1 at hv; omega
      have hs0 : Equiv.swap (I 1) (I 1 + 1) (I 0) = I 0 :=
        Equiv.swap_apply_of_ne_of_ne (I.injective.ne (by decide)) fun h ↦ by
          have hv := congrArg Fin.val h; rw [Fin.val_add_one_of_lt' hltL] at hv; omega
      rw [bondTerm_two_eq hL w F hw (I 1) I (a := I 0) (b := I 1 + 1)
        (by rw [Fin.val_add_one_of_lt' hltL]; omega) (Or.inl ⟨hs0, Equiv.swap_apply_left _ _⟩),
        Fin.val_add_one_of_lt' hltL]
      simp [hltL, hneL]
    · have hI1 : I 1 = ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ :=
        Fin.ext (by change (I 1 : ℕ) = L - 1; omega)
      have hne0 : I 0 ≠ 0 := fun h ↦ h10 (by rw [hI1, fin_last_add_one_eq_zero L, h])
      have h0pos : ((0 : Fin L) : ℕ) < (I 0 : ℕ) := by
        rw [Fin.val_zero]; exact Nat.pos_of_ne_zero fun h ↦ hne0 (Fin.ext (by simpa using h))
      have hs0 : Equiv.swap (I 1) (I 1 + 1) (I 0) = I 0 := by
        rw [hI1, fin_last_add_one_eq_zero]
        exact Equiv.swap_apply_of_ne_of_ne (hI1 ▸ (I.injective.ne (by decide))) hne0
      have hs1 : Equiv.swap (I 1) (I 1 + 1) (I 1) = 0 := by
        rw [hI1, fin_last_add_one_eq_zero]; exact Equiv.swap_apply_left _ _
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hltL,
        bondTerm_two_eq hL w F hw (I 1) I h0pos (Or.inr ⟨hs0, hs1⟩), hI1, Fin.val_zero]
      simp
  have hr0 : I 0 + 1 ≠ I 1 → bondPhase hL 2 (I 0) * w (bondSwapConfig (I 0) I) =
      F ((I 0 : ℕ) + 1) (I 1 : ℕ) := fun h01 ↦ by
    have h0L : (I 0 : ℕ) + 1 < L := by omega
    have hneL : I 0 ≠ ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := fun h ↦ by
      have := congrArg Fin.val h; change (I 0 : ℕ) = L - 1 at this; omega
    rw [bondTerm_two_eq hL w F hw (I 0) I (a := I 0 + 1) (b := I 1)
      (by rw [Fin.val_add_one_of_lt' h0L]; have := mt h01_eq.mpr; omega)
      (Or.inl ⟨Equiv.swap_apply_left _ _,
        Equiv.swap_apply_of_ne_of_ne (I.injective.ne (by decide)).symm h01.symm⟩),
      Fin.val_add_one_of_lt' h0L]
    simp [hneL]
  have hl1 : I 0 + 1 ≠ I 1 → bondPhase hL 2 (I 1 - 1) * w (bondSwapConfig (I 1 - 1) I) =
      F (I 0 : ℕ) ((I 1 : ℕ) - 1) := fun h01 ↦ by
    have hsub := fin_sub_one_val (I 1) (by omega)
    have hneL : I 1 - 1 ≠ ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; rw [hsub] at hv; change _ = L - 1 at hv; omega
    have hs0 : Equiv.swap (I 1 - 1) ((I 1 - 1) + 1) (I 0) = I 0 := by
      rw [sub_add_cancel]; exact Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ h01 (eq_add_of_sub_eq h.symm).symm) (I.injective.ne (by decide))
    rw [bondTerm_two_eq hL w F hw (I 1 - 1) I (a := I 0) (b := I 1 - 1)
      (by rw [hsub]; have := mt h01_eq.mpr; omega)
      (Or.inl ⟨hs0, by rw [sub_add_cancel]; exact Equiv.swap_apply_right _ _⟩), hsub]
    simp [hneL]
  simp only [ne_eq, ← h01_eq, ← h10_eq]
  by_cases h10 : I 1 + 1 = I 0 <;> by_cases h01 : I 0 + 1 = I 1
  · simp [h10, h01]
  · simp only [h10, h01, not_true_eq_false, not_false_eq_true, ↓reduceIte, hr0 h01, hl1 h01,
      zero_add]; ring
  · simp only [h10, h01, not_true_eq_false, not_false_eq_true, ↓reduceIte, hl0 h10, hr1 h10,
      add_zero]; ring
  · simp only [h10, h01, not_false_eq_true, ↓reduceIte, hl0 h10, hr1 h10, hr0 h01, hl1 h01]; ring

private lemma scarLaplacian_twoBodySepWeight_eq {L : ℕ} [NeZero L] (hL3 : 3 ≤ L) (Δ : ℝ)
    (t : ℂ) (ht : t ^ L = 1) (u : ℕ → ℂ)
    (hapbc : ∀ r : ℕ, 1 ≤ r → r < L → u (L - r) = -(t⁻¹) ^ r * u r) (I : SiteConfig L 2) :
    let r := (I 0 : ℕ); let s := (I 1 : ℕ) - (I 0 : ℕ)
    scarLaplacian (by omega) Δ (twoBodySepWeight L t u) I =
      if s = 1 then t ^ r * ((1 + t⁻¹) * u 2 - (4 + 2 * (Δ : ℂ)) * u 1)
      else if s = L - 1 then -t⁻¹ * ((1 + t⁻¹) * u 2 - (4 + 2 * (Δ : ℂ)) * u 1)
      else t ^ r * ((1 + t⁻¹) * u (s + 1) + (1 + t) * u (s - 1) - 4 * u s) := by
  have ht0 : t ≠ 0 := by intro h0; subst h0; simp [zero_pow (by omega : L ≠ 0)] at ht
  have hlt := siteConfig_two_lt I; have hI1b := (I 1).2
  obtain ⟨r, hr⟩ : ∃ r, (I 0 : ℕ) = r := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, (I 1 : ℕ) = j := ⟨_, rfl⟩
  rw [hr] at hlt; rw [hj] at hlt hI1b
  obtain ⟨s, hs⟩ : ∃ s, j - r = s := ⟨_, rfl⟩
  let F : ℕ → ℕ → ℂ := fun a b ↦ t ^ a * u (b - a)
  rw [scarLaplacian_two_of_fn (by omega) Δ (twoBodySepWeight L t u) F (fun _ ↦ rfl) I]
  have hwI : twoBodySepWeight L t u I = t ^ r * u s := by simp [twoBodySepWeight_apply, hr, hj, hs]
  dsimp only; rw [hr, hj, hs]; change _ = _
  have hadj : j = r + 1 ↔ s = 1 := by omega
  have hwrap : (r = 0 ∧ j = L - 1) ↔ s = L - 1 := by omega
  have hl0 : s ≠ L - 1 →
      (if 0 < r then F (r - 1) j else -F j (L - 1)) = t ^ r * (t⁻¹ * u (s + 1)) := fun hsL ↦ by
    dsimp only [F]; split_ifs with hrpos
    · have htr : t ^ (r - 1) = t ^ r * t⁻¹ := mul_right_cancel₀ ht0 (by
        rw [mul_assoc, inv_mul_cancel₀ ht0, mul_one, ← pow_succ, Nat.sub_add_cancel hrpos])
      rw [show j - (r - 1) = s + 1 by omega, htr]; ring
    · have hr0 : r = 0 := by omega
      have hIs : j = s := by omega
      have hap := hapbc (s + 1) (Nat.succ_pos _) (by omega)
      rw [show L - (s + 1) = L - 1 - j by omega, hIs] at hap
      have htp : t ^ s * ((t⁻¹) ^ s * t⁻¹) = t⁻¹ := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0, one_pow, one_mul]
      rw [hr0, pow_zero, one_mul, hIs, hap, pow_succ]; linear_combination (u (s + 1)) * htp
  have hr1 : s ≠ L - 1 →
      (if j + 1 < L then F r (j + 1) else -F 0 r) = t ^ r * u (s + 1) := fun hsL ↦ by
    dsimp only [F]; split_ifs with hlt'
    · rw [show j + 1 - r = s + 1 by omega]
    · have hap := hapbc (s + 1) (Nat.succ_pos _) (by omega)
      rw [show L - (s + 1) = r by omega] at hap
      have htp : t ^ L * (t⁻¹) ^ (s + 1) = t ^ r := by
        rw [← show r + (s + 1) = L by omega, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0,
          one_pow, mul_one]
      rw [pow_zero, one_mul, tsub_zero, hap, ← htp, ht]; ring
  simp only [hadj, hwrap, ne_eq, hwI]
  by_cases hs1 : s = 1
  · have hsL : s ≠ L - 1 := by omega
    have hl := hl0 hsL; have hr' := hr1 hsL
    simp only [hsL, not_false_eq_true, ↓reduceIte] at hl hr' ⊢
    simp only [hs1, ↓reduceIte, not_true_eq_false, hl, hr']; ring
  · by_cases hsL : s = L - 1
    · have hr0 : r = 0 := by omega
      have hu1 : u (L - 1) = -t⁻¹ * u 1 := by simpa using hapbc 1 Nat.one_pos (by omega)
      have hu2 : u (L - 2) = -(t⁻¹) ^ 2 * u 2 := hapbc 2 (by omega) (by omega)
      simp only [hs1, not_false_eq_true, ↓reduceIte]
      simp only [hsL, hr0, not_true_eq_false, ↓reduceIte, F, show j - 1 = L - 2 by omega,
        tsub_zero, pow_zero, hu1, hu2]
      field_simp [ht0]; ring
    · have hl := hl0 hsL; have hr' := hr1 hsL
      simp only [hs1, hsL, not_false_eq_true, ↓reduceIte, hl, hr', F,
        show j - (r + 1) = s - 1 by omega, show j - 1 - r = s - 1 by omega, pow_succ']
      ring

/-- Exact equivalence between `scarLaplacian hL Δ (twoBodySepWeight L t u) I = -(E + L) * w I`
(`\eqref{eq:reccur}`) and `\eqref{eq:ini2}` plus `\eqref{eq:2reccur}` (cleared-denominator form,
for $t^L = 1$ and $L \ge 3$). -/
theorem scarLaplacian_twoBodySepWeight_eq_iff {L : ℕ} [NeZero L] (hL3 : 3 ≤ L) (Δ : ℝ)
    (t : ℂ) (ht : t ^ L = 1) (u : ℕ → ℂ)
    (hapbc : ∀ r : ℕ, 1 ≤ r → r < L → u (L - r) = -(t⁻¹) ^ r * u r) (E : ℂ) :
    (∀ I : SiteConfig L 2,
      scarLaplacian (by omega) Δ (twoBodySepWeight L t u) I =
        -(E + (L : ℂ)) * twoBodySepWeight L t u I) ↔
      (1 + t⁻¹) * u 2 = (-(E + (L : ℂ) - 4) + 2 * (Δ : ℂ)) * u 1 ∧
      (∀ s : ℕ, 2 ≤ s → s ≤ L - 2 →
        (1 + t) * u (s + 1) - (-(E + (L : ℂ) - 4)) * t * u s +
          t * (1 + t) * u (s - 1) = 0) := by
  have ht0 : t ≠ 0 := by intro h0; subst h0; simp [zero_pow (by omega : L ≠ 0)] at ht
  set e : ℂ := -(E + (L : ℂ) - 4)
  constructor
  · intro hall; refine ⟨?_, fun s hs2 hsL ↦ ?_⟩
    · have hI := hall (twoSiteConfig L 0 1 (by omega) one_pos)
      rw [scarLaplacian_twoBodySepWeight_eq hL3 Δ t ht u hapbc] at hI
      simp only [twoSiteConfig_zero, twoSiteConfig_one, zero_add, tsub_zero, ↓reduceIte,
        twoBodySepWeight_apply, pow_zero, one_mul] at hI
      linear_combination hI
    · have hI := hall (twoSiteConfig L 0 s (by omega) (by omega))
      rw [scarLaplacian_twoBodySepWeight_eq hL3 Δ t ht u hapbc] at hI
      have hs1 : s ≠ 1 := by omega
      have hsL' : s ≠ L - 1 := by omega
      simp only [twoSiteConfig_zero, twoSiteConfig_one, zero_add, tsub_zero,
        twoBodySepWeight_apply, pow_zero, one_mul, hs1, hsL', ↓reduceIte] at hI
      have hdiv : (1 + t⁻¹) * u (s + 1) + (1 + t) * u (s - 1) - e * u s = 0 := by
        linear_combination hI
      have hmul : (1 + t) * u (s + 1) - e * t * u s + t * (1 + t) * u (s - 1) =
          t * ((1 + t⁻¹) * u (s + 1) + (1 + t) * u (s - 1) - e * u s) := by
        field_simp [ht0]; ring
      rw [hmul, hdiv, mul_zero]
  · rintro ⟨hini, hrec⟩ I
    rw [scarLaplacian_twoBodySepWeight_eq hL3 Δ t ht u hapbc]
    set r := (I 0 : ℕ); set s := (I 1 : ℕ) - (I 0 : ℕ)
    have hlt := siteConfig_two_lt I; have hI1b := (I 1).2
    have hwI : twoBodySepWeight L t u I = t ^ r * u s := rfl
    rw [hwI]; split_ifs with hs1 hsL
    · rw [hs1]; linear_combination t ^ r * hini
    · have hap1 : u (L - 1) = -t⁻¹ * u 1 := by simpa using hapbc 1 Nat.one_pos (by omega)
      have hr0 : r = 0 := by omega
      rw [hr0, pow_zero, one_mul, hsL, hap1]; linear_combination -t⁻¹ * hini
    · have hstep := hrec s (by omega) (by omega)
      have hstep' : (1 + t⁻¹) * u (s + 1) + (1 + t) * u (s - 1) - e * u s = 0 :=
        mul_left_cancel₀ ht0 (by field_simp [ht0]; linear_combination hstep)
      linear_combination t ^ r * hstep'

/-- Divided form of `\eqref{eq:2reccur}` when $1 + t \neq 0$. -/
theorem scarLaplacian_twoBodySepWeight_eq_iff_div {L : ℕ} [NeZero L] (hL3 : 3 ≤ L) (Δ : ℝ)
    (t : ℂ) (ht : t ^ L = 1) (ht1 : 1 + t ≠ 0) (u : ℕ → ℂ)
    (hapbc : ∀ r : ℕ, 1 ≤ r → r < L → u (L - r) = -(t⁻¹) ^ r * u r) (E : ℂ) :
    (∀ I : SiteConfig L 2,
      scarLaplacian (by omega) Δ (twoBodySepWeight L t u) I =
        -(E + (L : ℂ)) * twoBodySepWeight L t u I) ↔
      (1 + t⁻¹) * u 2 = (-(E + (L : ℂ) - 4) + 2 * (Δ : ℂ)) * u 1 ∧
      (∀ s : ℕ, 2 ≤ s → s ≤ L - 2 →
        u (s + 1) - (-(E + (L : ℂ) - 4)) * t / (1 + t) * u s + t * u (s - 1) = 0) := by
  rw [scarLaplacian_twoBodySepWeight_eq_iff hL3 Δ t ht u hapbc E]
  refine and_congr_right fun _ ↦ forall₃_congr fun s _ _ ↦ ?_
  have hid : (1 + t) * (u (s + 1) - -(E + (L : ℂ) - 4) * t / (1 + t) * u s + t * u (s - 1)) =
      (1 + t) * u (s + 1) - -(E + (L : ℂ) - 4) * t * u s + t * (1 + t) * u (s - 1) := by
    field_simp [ht1]
  exact ⟨fun h ↦ mul_left_cancel₀ ht1 (by rw [hid, h, mul_zero]),
    fun h ↦ by rw [← hid, h, mul_zero]⟩

/-- Impossibility of a nontrivial isotropic ($\Delta = 0$) solution when $D = 0$: any sequence
satisfying `\eqref{eq:ini2}`, `\eqref{eq:2reccur}`, and `u (L - 1) = -t⁻¹ * u 1` vanishes
identically on $1 \le s \le L - 1$. -/
theorem twoBodyRecurrence_discriminant_zero_eq_zero {L : ℕ} (hL : 2 ≤ L) (t e : ℂ)
    (ht : t ^ L = 1) (ht1 : 1 + t ≠ 0) (hD : (e * t / (1 + t)) ^ 2 - 4 * t = 0) (u : ℕ → ℂ)
    (hini : (1 + t) * u 2 = e * t * u 1)
    (hrec : ∀ s : ℕ, 2 ≤ s → s ≤ L - 2 → u (s + 1) - e * t / (1 + t) * u s + t * u (s - 1) = 0)
    (hapbc : u (L - 1) = -t⁻¹ * u 1) :
    ∀ s : ℕ, 1 ≤ s → s ≤ L - 1 → u s = 0 := by
  have ht0 : t ≠ 0 := by intro h0; subst h0; simp [zero_pow (by omega : L ≠ 0)] at ht
  rcases eq_or_lt_of_le hL with rfl | hL3
  · have ht1' : t = 1 := (mul_eq_zero.mp (by linear_combination ht :
        (t - 1) * (t + 1) = 0)).elim sub_eq_zero.mp fun h ↦ absurd (by linear_combination h) ht1
    have hu1 : u 1 = 0 := by
      norm_num at hapbc; rw [ht1', inv_one] at hapbc; linear_combination (1 / 2 : ℂ) * hapbc
    intro s hs1 hs2
    have hs_eq : s = 1 := by omega
    subst hs_eq; exact hu1
  · set r₀ : ℂ := e * t / (2 * (1 + t))
    have hr₀_sq : r₀ ^ 2 = t := by
      have hsq := sub_eq_zero.mp hD; dsimp only [r₀]; field_simp [ht1] at hsq ⊢
      linear_combination hsq
    have he_eq : e * t / (1 + t) = 2 * r₀ := by dsimp only [r₀]; field_simp [ht1]
    have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ ht0 (by rw [← hr₀_sq, h0]; norm_num)
    have hformula : ∀ s : ℕ, 1 ≤ s → s ≤ L - 1 → u s = (s : ℂ) * r₀ ^ (s - 1) * u 1 := by
      intro s; induction s using Nat.strong_induction_on with
      | _ s ih =>
        intro hs1 hsL
        rcases eq_or_lt_of_le hs1 with rfl | hs2; · simp
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs2) with rfl | hs3
        · simpa using mul_left_cancel₀ ht1 (by
            calc (1 + t) * u 2 = e * t * u 1 := hini
              _ = (1 + t) * (2 * r₀ * u 1) := by rw [← he_eq]; field_simp [ht1])
        · obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
          have ih1 := ih k (by omega) (by omega) (by omega)
          have ih0 := ih (k - 1) (by omega) (by omega) (by omega)
          have hu_step : u (k + 1) = 2 * r₀ * u k - r₀ ^ 2 * u (k - 1) := by
            have hstep := hrec k (by omega) (by omega); rw [he_eq] at hstep; rw [hr₀_sq]
            linear_combination hstep
          have hk1 : ((k + 1 : ℕ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
          have hkm1 : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
          have hp1 : r₀ ^ (k - 1) = r₀ ^ (k - 2) * r₀ := by
            rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
          have hp2 : r₀ ^ k = r₀ ^ (k - 2) * r₀ ^ 2 := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hu_step, ih1, ih0, hk1, hkm1, Nat.add_sub_cancel, show k - 1 - 1 = k - 2 by omega,
            hp1, hp2]; ring
    have hpowL : r₀ ^ L = 1 ∨ r₀ ^ L = -1 := (mul_eq_zero.mp (by
      calc (r₀ ^ L - 1) * (r₀ ^ L + 1) = (r₀ ^ 2) ^ L - 1 := by
            rw [← pow_mul, mul_comm 2 L, pow_mul]; ring
        _ = 0 := by rw [hr₀_sq, ht, sub_self])).elim (fun h ↦ Or.inl (sub_eq_zero.mp h))
      fun h ↦ Or.inr (by linear_combination h)
    have hcoeff_ne : ((L - 1 : ℕ) : ℂ) * r₀ ^ L + 1 ≠ 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      rcases hpowL with h1 | h1
      · rw [h1, mul_one, sub_add_cancel]; exact Nat.cast_ne_zero.mpr (by omega)
      · rw [h1]; intro habs; have hre := congrArg Complex.re habs; simp at hre
        have : (L : ℝ) ≥ 3 := by exact_mod_cast hL3
        linarith
    have hu1_eq : (((L - 1 : ℕ) : ℂ) * r₀ ^ L + 1) * u 1 = 0 := by
      calc (((L - 1 : ℕ) : ℂ) * r₀ ^ L + 1) * u 1
          = r₀ ^ 2 * (u (L - 1) + t⁻¹ * u 1) := by
              rw [hformula (L - 1) (by omega) le_rfl, ← hr₀_sq]; field_simp [hr₀_ne]
              rw [mul_assoc, ← pow_add, show 2 + (L - 1 - 1) = L by omega]; ring
        _ = 0 := by rw [hapbc]; ring
    intro s hs1 hsL
    rw [hformula s hs1 hsL, (mul_eq_zero.mp hu1_eq).resolve_left hcoeff_ne, mul_zero]

/-- Explicit repeated-root ansatz $u(s) = (c_0 + c_1 s) r_0^s$ ($r_0^2 = t$) at $D = 0$:
satisfying `\eqref{eq:ini2}` and `\eqref{eq:2apbc}` forces $c_0 = c_1 = 0$ and $u \equiv 0$. -/
theorem twoBodyDoubleRoot_ansatz_eq_zero {L : ℕ} (hL : 2 ≤ L) (t e r₀ c₀ c₁ : ℂ)
    (ht : t ^ L = 1) (ht1 : 1 + t ≠ 0) (hr₀ : r₀ ^ 2 = t) (he : e * t / (1 + t) = 2 * r₀)
    (hini : (1 + t) * ((c₀ + c₁ * 2) * r₀ ^ 2) = e * t * ((c₀ + c₁ * 1) * r₀ ^ 1))
    (hapbc : (c₀ + c₁ * ((L - 1 : ℕ) : ℂ)) * r₀ ^ (L - 1) = -t⁻¹ * ((c₀ + c₁ * 1) * r₀ ^ 1)) :
    c₀ = 0 ∧ c₁ = 0 ∧ ∀ s : ℕ, (c₀ + c₁ * (s : ℂ)) * r₀ ^ s = 0 := by
  have ht0 : t ≠ 0 := by intro h0; subst h0; simp [zero_pow (by omega : L ≠ 0)] at ht
  have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ ht0 (by rw [← hr₀, h0]; norm_num)
  let u : ℕ → ℂ := fun s ↦ (c₀ + c₁ * (s : ℂ)) * r₀ ^ s
  have hrec : ∀ s : ℕ, 2 ≤ s → s ≤ L - 2 →
      u (s + 1) - e * t / (1 + t) * u s + t * u (s - 1) = 0 := fun s hs2 _ ↦ by
    dsimp only [u]; rw [he, ← hr₀]
    have hs1c : ((s + 1 : ℕ) : ℂ) = (s : ℂ) + 1 := by push_cast; ring
    have hsm1c : ((s - 1 : ℕ) : ℂ) = (s : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ s)]; norm_num
    have hp1 : r₀ ^ s = r₀ ^ (s - 1) * r₀ := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
    have hp2 : r₀ ^ (s + 1) = r₀ ^ (s - 1) * r₀ ^ 2 := by
      conv_lhs => rw [show s + 1 = (s - 1) + 2 by omega, pow_add]
    rw [hs1c, hsm1c, hp1, hp2]; ring
  have hini' : (1 + t) * u 2 = e * t * u 1 := by simpa [u] using hini
  have hu1 : u 1 = 0 := twoBodyRecurrence_discriminant_zero_eq_zero hL t e ht ht1
    (by rw [he, ← hr₀]; ring) u hini' hrec (by simpa [u] using hapbc) 1 le_rfl (by omega)
  have hc01 : c₀ + c₁ = 0 := (mul_eq_zero.mp (by simpa [u] using hu1)).resolve_right hr₀_ne
  have hc02 : c₀ + c₁ * 2 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp
    (by simpa [u, hu1] using hini')).resolve_left ht1)).resolve_right (pow_ne_zero 2 hr₀_ne)
  have hc₁ : c₁ = 0 := by linear_combination hc02 - hc01
  have hc₀ : c₀ = 0 := by linear_combination hc01 - hc₁
  exact ⟨hc₀, hc₁, fun s ↦ by simp [hc₀, hc₁]⟩

/-! ### 3. Isotropic ($\Delta = 0$) solution, Bethe eigenstates, and $O(1/L^2)$ spectral gap -/

/-- Isotropic ($\Delta = 0$) recurrence sequence `\eqref{eq:2coeff}`:
$a_r^{(s)} = e^{i\theta(2r + s - 1)} \sin(s\alpha) / \sin\alpha$. -/
noncomputable def twoBodyIsoSeq (θ α : ℝ) (r : ℤ) (s : ℕ) : ℂ :=
  Complex.exp (Complex.I * θ * (2 * (r : ℂ) + (s : ℂ) - 1)) * (Real.sin (s * α) / Real.sin α)

/-- Unfolded formula for `twoBodyIsoSeq`. -/
theorem twoBodyIsoSeq_def (θ α : ℝ) (r : ℤ) (s : ℕ) :
    twoBodyIsoSeq θ α r s =
      Complex.exp (Complex.I * θ * (2 * (r : ℂ) + (s : ℂ) - 1)) *
        (Real.sin (s * α) / Real.sin α) := by rfl

@[simp] theorem twoBodyIsoSeq_apply (θ α : ℝ) (r : ℤ) (s : ℕ) :
    twoBodyIsoSeq θ α r s =
      Complex.exp (Complex.I * θ * (2 * (r : ℂ) + (s : ℂ) - 1)) *
        (Real.sin (s * α) / Real.sin α) := by rfl

/-- Isotropic two-body weight on `SiteConfig L 2`. -/
noncomputable def twoBodyWeightIso (L : ℕ) (θ α : ℝ) (I : SiteConfig L 2) : ℂ :=
  twoBodyIsoSeq θ α (I 0 : ℕ) ((I 1 : ℕ) - (I 0 : ℕ))

/-- Unfolded formula for `twoBodyWeightIso`. -/
theorem twoBodyWeightIso_def (L : ℕ) (θ α : ℝ) (I : SiteConfig L 2) :
    twoBodyWeightIso L θ α I = twoBodyIsoSeq θ α (I 0 : ℕ) ((I 1 : ℕ) - (I 0 : ℕ)) := by rfl

@[simp] theorem twoBodyWeightIso_apply (L : ℕ) (θ α : ℝ) (I : SiteConfig L 2) :
    twoBodyWeightIso L θ α I = twoBodyIsoSeq θ α (I 0 : ℕ) ((I 1 : ℕ) - (I 0 : ℕ)) := by rfl

/-- Two-body Bethe Ansatz weight $\mu_1^i \mu_2^j - S_{12} \mu_1^j \mu_2^i$ on `SiteConfig L 2`
(`\eqref{eq:gsstate}` and line 288). -/
def twoBodyBetheWeight (L : ℕ) (S₁₂ μ₁ μ₂ : ℂ) (I : SiteConfig L 2) : ℂ :=
  μ₁ ^ (I 0 : ℕ) * μ₂ ^ (I 1 : ℕ) - S₁₂ * μ₁ ^ (I 1 : ℕ) * μ₂ ^ (I 0 : ℕ)

/-- Unfolded formula for `twoBodyBetheWeight`. -/
theorem twoBodyBetheWeight_def (L : ℕ) (S₁₂ μ₁ μ₂ : ℂ) (I : SiteConfig L 2) :
    twoBodyBetheWeight L S₁₂ μ₁ μ₂ I =
      μ₁ ^ (I 0 : ℕ) * μ₂ ^ (I 1 : ℕ) - S₁₂ * μ₁ ^ (I 1 : ℕ) * μ₂ ^ (I 0 : ℕ) := by rfl

@[simp] theorem twoBodyBetheWeight_apply (L : ℕ) (S₁₂ μ₁ μ₂ : ℂ) (I : SiteConfig L 2) :
    twoBodyBetheWeight L S₁₂ μ₁ μ₂ I =
      μ₁ ^ (I 0 : ℕ) * μ₂ ^ (I 1 : ℕ) - S₁₂ * μ₁ ^ (I 1 : ℕ) * μ₂ ^ (I 0 : ℕ) := by rfl

private lemma exp_I_sub_exp_neg_I (x : ℝ) :
    Complex.exp (Complex.I * x) - Complex.exp (-Complex.I * x) = 2 * Complex.I * Real.sin x := by
  rw [show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring,
    show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma exp_I_add_exp_neg_I (x : ℝ) :
    Complex.exp (Complex.I * x) + Complex.exp (-Complex.I * x) = 2 * Real.cos x := by
  rw [show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring,
    show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- Equivalence between the isotropic Slater weight `\eqref{eq:gsstate}` and the recurrence
solution `\eqref{eq:2coeff}` (`twoBodyWeightIso`). -/
theorem twoBodyBetheWeight_iso_eq_smul_twoBodyWeightIso {L : ℕ} (θ α : ℝ)
    (hsin : Real.sin α ≠ 0) (I : SiteConfig L 2) :
    twoBodyBetheWeight L 1 (Complex.exp (Complex.I * (θ - α)))
        (Complex.exp (Complex.I * (θ + α))) I =
      (2 * Complex.I * Complex.exp (Complex.I * θ) * Real.sin α) *
        twoBodyWeightIso L θ α I := by
  have hlt := siteConfig_two_lt I
  obtain ⟨i, hi⟩ : ∃ i, (I 0 : ℕ) = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, (I 1 : ℕ) = j := ⟨_, rfl⟩
  rw [hi] at hlt; rw [hj] at hlt; set s := j - i
  have hj_c : (j : ℂ) = (i : ℂ) + (s : ℂ) := by exact_mod_cast (by omega : j = i + s)
  have hsin_c : (Real.sin α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  simp only [twoBodyBetheWeight_apply, twoBodyWeightIso_apply, twoBodyIsoSeq_apply, hi, hj,
    one_mul, ← Complex.exp_nat_mul, Int.cast_natCast]
  rw [hj_c, ← Complex.exp_add, ← Complex.exp_add]
  have h1 : (i : ℂ) * (Complex.I * ((θ : ℂ) - α)) + ((i : ℂ) + s) * (Complex.I * (θ + α)) =
      Complex.I * θ * (2 * i + s) + Complex.I * ((s : ℝ) * α : ℝ) := by push_cast; ring
  have h2 : ((i : ℂ) + s) * (Complex.I * ((θ : ℂ) - α)) + i * (Complex.I * (θ + α)) =
      Complex.I * θ * (2 * i + s) + (-Complex.I * ((s : ℝ) * α : ℝ)) := by push_cast; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_sub, exp_I_sub_exp_neg_I]
  have h3 : Complex.I * θ + Complex.I * θ * (2 * (i : ℂ) + s - 1) =
      Complex.I * θ * (2 * i + s) := by ring
  rw [show (2 * Complex.I * Complex.exp (Complex.I * θ) * Real.sin α) *
      (Complex.exp (Complex.I * θ * (2 * (i : ℂ) + ((j - i : ℕ) : ℂ) - 1)) *
        (Real.sin (((j - i : ℕ) : ℝ) * α) / Real.sin α)) =
      (Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * θ * (2 * (i : ℂ) + s - 1))) *
        (2 * Complex.I * Real.sin (s * α) * (Real.sin α / Real.sin α)) by
      rw [show j - i = s from rfl]; ring,
    ← Complex.exp_add, h3, div_self hsin_c, mul_one]

/-- When $e^{2iL\theta} = 1$ and $e^{iL(\alpha - \theta)} = 1$, `twoBodyIsoSeq θ α` satisfies
`IsTwoBodyAPBC L`. -/
theorem twoBodyIsoSeq_isTwoBodyAPBC {L : ℕ} (_hL : 1 ≤ L) (θ α : ℝ)
    (ht : Complex.exp (2 * Complex.I * L * θ) = 1)
    (hq : Complex.exp (Complex.I * L * (α - θ)) = 1) :
    IsTwoBodyAPBC L (twoBodyIsoSeq θ α) := by
  refine ⟨Complex.exp (2 * Complex.I * θ), ?_, fun r s ↦ ?_, fun r hr1 hrL ↦ ?_⟩
  · rw [← Complex.exp_nat_mul, show (L : ℂ) * (2 * Complex.I * θ) = 2 * Complex.I * L * θ by ring,
      ht]
  · simp only [twoBodyIsoSeq_apply, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  · set ε := Complex.exp (Complex.I * L * θ)
    have hε : ε ^ 2 = 1 := by
      dsimp only [ε]; rw [← Complex.exp_nat_mul]
      convert ht using 2; push_cast; ring
    have hε_pm : ε = 1 ∨ ε = -1 := (mul_eq_zero.mp (by
      linear_combination hε : (ε - 1) * (ε + 1) = 0)).elim
      (fun h ↦ Or.inl (sub_eq_zero.mp h)) fun h ↦ Or.inr (by linear_combination h)
    have hLα : Complex.exp (Complex.I * L * α) = ε := by
      dsimp only [ε]
      rw [show Complex.I * L * (α : ℂ) = Complex.I * L * θ + Complex.I * L * (α - θ) by ring,
        Complex.exp_add, hq, mul_one]
    have hre_exp : Real.cos ((L : ℝ) * α) = ε.re := by
      rw [← hLα, show Complex.I * L * (α : ℂ) = (((L : ℝ) * α : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re]
    have him_exp : Real.sin ((L : ℝ) * α) = 0 := by
      have him := congrArg Complex.im hLα
      rw [show Complex.I * L * (α : ℂ) = (((L : ℝ) * α : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_im] at him
      rcases hε_pm with h1 | h1 <;>
        simp only [h1, Complex.one_im, Complex.neg_im, neg_zero] at him <;> exact him
    have hsin_L : Real.sin (((L - r : ℕ) : ℝ) * α) = -ε.re * Real.sin ((r : ℝ) * α) := by
      rw [Nat.cast_sub (le_of_lt hrL), sub_mul, Real.sin_sub, him_exp, zero_mul, hre_exp]; ring
    have hexp_L : Complex.exp (Complex.I * θ * (2 * (r : ℂ) + ((L - r : ℕ) : ℂ) - 1)) =
        ε * Complex.exp (Complex.I * θ * ((r : ℂ) - 1)) := by
      dsimp only [ε]; rw [← Complex.exp_add, Nat.cast_sub (le_of_lt hrL)]; congr 1; ring
    have hε_re : ε * (ε.re : ℂ) = 1 := by rcases hε_pm with h1 | h1 <;> simp [h1]
    simp only [twoBodyIsoSeq_apply, hexp_L, hsin_L, Int.cast_natCast, Int.cast_zero, mul_zero,
      zero_add, Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination (Real.sin ((r : ℝ) * α) / Real.sin α : ℂ) *
      (-Complex.exp (Complex.I * θ * ((r : ℂ) - 1)) * hε_re)

/-- General two-body Bethe Laplacian identity valid for all $L \ge 2$ and $\Delta \in \mathbb{R}$
whenever $\mu_1^L S_{12} = 1$, $\mu_2^L = S_{12}$, and the two-body scattering equation holds. -/
theorem scarLaplacian_twoBodyBetheWeight {L : ℕ} [NeZero L] (hL : 2 ≤ L) (Δ : ℝ)
    (S₁₂ μ₁ μ₂ : ℂ) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0)
    (hbc₁ : μ₁ ^ L * S₁₂ = 1) (hbc₂ : μ₂ ^ L = S₁₂)
    (hsc : (1 - S₁₂) * (μ₁ * μ₂ + 1) + 2 * (Δ : ℂ) * (μ₂ - S₁₂ * μ₁) = 0)
    (I : SiteConfig L 2) :
    scarLaplacian hL Δ (twoBodyBetheWeight L S₁₂ μ₁ μ₂) I =
      (μ₁ + μ₁⁻¹ + μ₂ + μ₂⁻¹ - 4) * twoBodyBetheWeight L S₁₂ μ₁ μ₂ I := by
  let F : ℕ → ℕ → ℂ := fun a b ↦ μ₁ ^ a * μ₂ ^ b - S₁₂ * μ₁ ^ b * μ₂ ^ a
  obtain ⟨i, hi⟩ : ∃ i, (I 0 : ℕ) = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, (I 1 : ℕ) = j := ⟨_, rfl⟩
  have hlt := siteConfig_two_lt I; have hI1b := (I 1).2; rw [hi] at hlt; rw [hj] at hlt hI1b
  rw [scarLaplacian_two_of_fn hL Δ (twoBodyBetheWeight L S₁₂ μ₁ μ₂) F (fun _ ↦ rfl) I]
  have hwI : twoBodyBetheWeight L S₁₂ μ₁ μ₂ I = F i j := by
    simp [twoBodyBetheWeight_apply, F, hi, hj]
  rw [hi, hj, hwI]
  let bulk := (μ₁⁻¹ * (μ₁ ^ i * μ₂ ^ j) - S₁₂ * μ₁ ^ j * (μ₂ ^ i * μ₂⁻¹)) +
    (μ₁ ^ i * (μ₂ ^ j * μ₂) - S₁₂ * (μ₁ ^ j * μ₁) * μ₂ ^ i) - 2 * F i j
  let adj := F (i + 1) j + F i (j - 1) - 2 * F i j
  have hl0 : (if 0 < i then F (i - 1) j else -F j (L - 1)) +
      (if j + 1 < L then F i (j + 1) else -F 0 i) - 2 * F i j = bulk := by
    have ha : (if 0 < i then F (i - 1) j else -F j (L - 1)) =
        μ₁⁻¹ * (μ₁ ^ i * μ₂ ^ j) - S₁₂ * μ₁ ^ j * (μ₂ ^ i * μ₂⁻¹) := by
      dsimp only [F]; split_ifs with h0
      · rw [show μ₁ ^ (i - 1) = μ₁ ^ i * μ₁⁻¹ from mul_right_cancel₀ hμ₁ (by
          rw [mul_assoc, inv_mul_cancel₀ hμ₁, mul_one, ← pow_succ, Nat.sub_add_cancel h0]),
          show μ₂ ^ (i - 1) = μ₂ ^ i * μ₂⁻¹ from mul_right_cancel₀ hμ₂ (by
          rw [mul_assoc, inv_mul_cancel₀ hμ₂, mul_one, ← pow_succ, Nat.sub_add_cancel h0])]; ring
      · have hi0 : i = 0 := by omega
        have h1 : S₁₂ * μ₁ ^ (L - 1) = μ₁⁻¹ := mul_right_cancel₀ hμ₁ (by
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ L), inv_mul_cancel₀ hμ₁,
            mul_comm, hbc₁])
        have h2 : μ₂ ^ (L - 1) = S₁₂ * μ₂⁻¹ := mul_right_cancel₀ hμ₂ (by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ L), hbc₂, mul_assoc,
            inv_mul_cancel₀ hμ₂, mul_one])
        rw [hi0, pow_zero, one_mul, h1, h2]; ring
    have hb : (if j + 1 < L then F i (j + 1) else -F 0 i) =
        μ₁ ^ i * (μ₂ ^ j * μ₂) - S₁₂ * (μ₁ ^ j * μ₁) * μ₂ ^ i := by
      dsimp only [F]; split_ifs with hL'
      · rw [pow_succ, pow_succ]
      · have hjL' : j + 1 = L := by omega
        rw [← hjL', pow_succ] at hbc₁ hbc₂
        rw [pow_zero, one_mul, pow_zero, mul_one, hbc₂]
        linear_combination μ₂ ^ i * hbc₁
    dsimp only [bulk]; rw [ha, hb]
  have hbulk_adj : bulk + adj = (μ₁ + μ₁⁻¹ + μ₂ + μ₂⁻¹ - 4) * F i j := by
    dsimp only [bulk, adj, F]
    rw [show μ₁ ^ (i + 1) = μ₁ ^ i * μ₁ by rw [pow_succ],
      show μ₂ ^ (i + 1) = μ₂ ^ i * μ₂ by rw [pow_succ],
      show μ₁ ^ j = μ₁ ^ (j - 1) * μ₁ by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)],
      show μ₂ ^ j = μ₂ ^ (j - 1) * μ₂ by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]]
    field_simp [hμ₁, hμ₂]; ring
  have hwrap_eq : i = 0 ∧ j = L - 1 → -(2 + 2 * (Δ : ℂ)) * F i j = bulk := fun ⟨hi0, hjL⟩ ↦ by
    have h1 : S₁₂ * μ₁ ^ (L - 1) = μ₁⁻¹ := mul_right_cancel₀ hμ₁ (by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ L), inv_mul_cancel₀ hμ₁,
        mul_comm, hbc₁])
    have h2 : μ₂ ^ (L - 1) = S₁₂ * μ₂⁻¹ := mul_right_cancel₀ hμ₂ (by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ L), hbc₂, mul_assoc,
        inv_mul_cancel₀ hμ₂, mul_one])
    have hpowL : S₁₂ * (μ₁ ^ (L - 1) * μ₁) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ L), mul_comm, hbc₁]
    dsimp only [bulk, F]; rw [hi0, hjL, pow_zero, one_mul, h2, h1, hpowL]
    field_simp [hμ₁, hμ₂]
    linear_combination hsc
  have hadj_eq : j = i + 1 → -(2 + 2 * (Δ : ℂ)) * F i j = adj := fun hj1 ↦ by
    dsimp only [adj, F]; rw [hj1, pow_succ, pow_succ, show i + 1 - 1 = i by omega]
    linear_combination -(μ₁ ^ i * μ₂ ^ i) * hsc
  rw [hl0]
  have hA : (if ¬(i = 0 ∧ j = L - 1) then bulk else 0) -
      (if i = 0 ∧ j = L - 1 then (1 : ℂ) else 0) * (2 + 2 * (Δ : ℂ)) * F i j = bulk := by
    by_cases h : i = 0 ∧ j = L - 1
    · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd h hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
      linear_combination hwrap_eq h
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
        ite_eq_right_iff.mpr (fun hn ↦ absurd hn h)]
      ring
  have hB : (if j ≠ i + 1 then adj else 0) -
      (if j = i + 1 then (1 : ℂ) else 0) * (2 + 2 * (Δ : ℂ)) * F i j = adj := by
    by_cases h : j = i + 1
    · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd h hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
      linear_combination hadj_eq h
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
        ite_eq_right_iff.mpr (fun hn ↦ absurd hn h)]
      ring
  linear_combination hA + hB + hbulk_adj

private lemma exp_add_inv_eq_two_cos (x : ℝ) :
    Complex.exp (Complex.I * x) + (Complex.exp (Complex.I * x))⁻¹ = 2 * Real.cos x := by
  rw [← Complex.exp_neg, show -(Complex.I * x) = -Complex.I * x by ring, exp_I_add_exp_neg_I]

/-- Exact isotropic ($\Delta = 0$) Bethe eigenstates `\eqref{eq:gsenergy}`–`\eqref{eq:gsstate}`:
when $(e^{i\theta_1})^L = (e^{i\theta_2})^L = 1$, `twoBodyBetheWeight L 1 μ₁ μ₂` gives an exact
eigenstate of `hamiltonian L N 0` with energy $-L + 4 - 2\cos\theta_1 - 2\cos\theta_2$. -/
theorem hamiltonian_scarState_twoBodyIso {L N : ℕ} [NeZero L] (hL : 2 ≤ L)
    (colors : Fin ((L - 2) + 1) ↪ Fin N) (θ₁ θ₂ : ℝ)
    (h1 : Complex.exp (Complex.I * θ₁) ^ L = 1) (h2 : Complex.exp (Complex.I * θ₂) ^ L = 1) :
    hamiltonian L N 0
        (scarState colors (twoBodyBetheWeight L 1 (Complex.exp (Complex.I * θ₁))
          (Complex.exp (Complex.I * θ₂)))) =
      (-(L : ℂ) + 4 - 2 * Real.cos θ₁ - 2 * Real.cos θ₂) •
        scarState colors (twoBodyBetheWeight L 1 (Complex.exp (Complex.I * θ₁))
          (Complex.exp (Complex.I * θ₂))) := by
  rw [hamiltonian_scarState_eq_smul_iff hL]
  intro I
  rw [scarLaplacian_twoBodyBetheWeight hL 0 1 _ _ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    (by simpa using h1) h2 (by simp)]
  rw [show Complex.exp (Complex.I * θ₁) + (Complex.exp (Complex.I * θ₁))⁻¹ +
      Complex.exp (Complex.I * θ₂) + (Complex.exp (Complex.I * θ₂))⁻¹ - 4 =
      (Complex.exp (Complex.I * θ₁) + (Complex.exp (Complex.I * θ₁))⁻¹) +
        (Complex.exp (Complex.I * θ₂) + (Complex.exp (Complex.I * θ₂))⁻¹) - 4 by ring,
    exp_add_inv_eq_two_cos, exp_add_inv_eq_two_cos]
  congr 1; ring

private lemma two_cos_sub_add_two_cos_add (θ α : ℝ) :
    2 * Real.cos (θ - α) + 2 * Real.cos (θ + α) = 4 * Real.cos θ * Real.cos α := by
  rw [Real.cos_sub, Real.cos_add]; ring

/-- Equivalent eigenstate theorem for the recurrence weight `twoBodyWeightIso L θ α` when
$\sin \alpha \neq 0$, $e^{2iL\theta} = 1$, and $e^{iL(\alpha - \theta)} = 1$. -/
theorem hamiltonian_scarState_twoBodyWeightIso {L N : ℕ} [NeZero L] (hL : 2 ≤ L)
    (colors : Fin ((L - 2) + 1) ↪ Fin N) (θ α : ℝ) (hsin : Real.sin α ≠ 0)
    (ht : Complex.exp (2 * Complex.I * L * θ) = 1)
    (hq : Complex.exp (Complex.I * L * (α - θ)) = 1) :
    hamiltonian L N 0 (scarState colors (twoBodyWeightIso L θ α)) =
      (-(L : ℂ) + 4 - 4 * Real.cos θ * Real.cos α) •
        scarState colors (twoBodyWeightIso L θ α) := by
  set c : ℂ := 2 * Complex.I * Complex.exp (Complex.I * θ) * Real.sin α
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    (Complex.exp_ne_zero _)) (Complex.ofReal_ne_zero.mpr hsin)
  have hw : scarState colors (twoBodyBetheWeight L 1 (Complex.exp (Complex.I * (θ - α)))
      (Complex.exp (Complex.I * (θ + α)))) = c • scarState colors (twoBodyWeightIso L θ α) := by
    rw [scarState_def, scarState_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [twoBodyBetheWeight_iso_eq_smul_twoBodyWeightIso θ α hsin I, smul_smul]
  have h1 : Complex.exp (Complex.I * ((θ - α : ℝ) : ℂ)) ^ L = 1 := by
    rw [← Complex.exp_nat_mul, show (L : ℂ) * (Complex.I * ((θ - α : ℝ) : ℂ)) =
      -(Complex.I * L * (α - θ)) by push_cast; ring, Complex.exp_neg, hq, inv_one]
  have h2 : Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ)) ^ L = 1 := by
    rw [← Complex.exp_nat_mul, show (L : ℂ) * (Complex.I * ((θ + α : ℝ) : ℂ)) =
      2 * Complex.I * L * θ + Complex.I * L * (α - θ) by push_cast; ring,
      Complex.exp_add, ht, hq, mul_one]
  have heig := hamiltonian_scarState_twoBodyIso hL colors (θ - α) (θ + α) h1 h2
  rw [Complex.ofReal_sub, Complex.ofReal_add] at heig
  rw [hw, map_smul] at heig
  conv_rhs at heig => rw [smul_comm]
  have hval := smul_right_injective _ hc heig
  have hcos : (2 : ℂ) * Real.cos (θ - α) + 2 * Real.cos (θ + α) =
      4 * Real.cos θ * Real.cos α := by exact_mod_cast two_cos_sub_add_two_cos_add θ α
  rw [hval]; congr 1; linear_combination -hcos

/-- Characterization of when the isotropic Slater state `twoBodyBetheWeight L 1 μ₁ μ₂` vanishes
(in particular for $\theta_1 = \theta_2$, line 265). -/
theorem scarState_twoBodyBetheWeight_one_eq_zero_iff {L N : ℕ} (hL : 2 ≤ L)
    (colors : Fin ((L - 2) + 1) ↪ Fin N) (μ₁ μ₂ : ℂ) :
    scarState colors (twoBodyBetheWeight L 1 μ₁ μ₂) = 0 ↔ μ₁ = μ₂ := by
  constructor
  · intro h0
    have hlin := Fintype.linearIndependent_iff.mp (linearIndependent_scarBasisKet colors)
    rw [scarState_def] at h0
    have hI := hlin (twoBodyBetheWeight L 1 μ₁ μ₂) h0 (twoSiteConfig L 0 1 (by omega) one_pos)
    simp only [twoBodyBetheWeight_apply, twoSiteConfig_zero, twoSiteConfig_one, pow_zero,
      zero_add, pow_one, one_mul, mul_one] at hI
    exact (sub_eq_zero.mp hI).symm
  · rintro rfl
    rw [scarState_def]; refine Finset.sum_eq_zero fun I _ ↦ ?_
    have h0 : twoBodyBetheWeight L 1 μ₁ μ₁ I = 0 := by simp [twoBodyBetheWeight_apply]; ring
    rw [h0, zero_smul]

/-- When $\theta_1 = \theta_2$, the isotropic two-body Bethe state vanishes identically. -/
theorem scarState_twoBodyIso_eq_zero_of_eq {L N : ℕ}
    (colors : Fin ((L - 2) + 1) ↪ Fin N) (θ : ℝ) :
    scarState colors (twoBodyBetheWeight L 1 (Complex.exp (Complex.I * θ))
      (Complex.exp (Complex.I * θ))) = 0 := by
  rw [scarState_def]; refine Finset.sum_eq_zero fun I _ ↦ ?_
  have h0 : twoBodyBetheWeight L 1 (Complex.exp (Complex.I * θ))
      (Complex.exp (Complex.I * θ)) I = 0 := by
    simp only [twoBodyBetheWeight_apply, one_mul]; ring
  rw [h0, zero_smul]

/-- Exact isotropic ground state in the two-body sector at $\theta_1 = 0$, $\theta_2 = 2\pi / L$
(line 266): nonzero for all $L \ge 2$ with eigenvalue $-L + 2 - 2\cos(2\pi / L)$. -/
theorem hamiltonian_scarState_twoBodyIso_groundState {L N : ℕ} [NeZero L] (hL : 2 ≤ L)
    (colors : Fin ((L - 2) + 1) ↪ Fin N) :
    let ψ := scarState colors (twoBodyBetheWeight L 1 (Complex.exp (Complex.I * 0))
      (Complex.exp (Complex.I * (2 * Real.pi / L))))
    ψ ≠ 0 ∧ hamiltonian L N 0 ψ =
      (-(L : ℂ) + 2 - 2 * Real.cos (2 * Real.pi / L)) • ψ := by
  have h1 : Complex.exp (Complex.I * (0 : ℝ)) ^ L = 1 := by simp
  have h2 : Complex.exp (Complex.I * ((2 * Real.pi / L : ℝ) : ℂ)) ^ L = 1 := by
    have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Complex.exp_nat_mul, show (L : ℂ) * (Complex.I * ((2 * Real.pi / L : ℝ) : ℂ)) =
      2 * Real.pi * Complex.I by push_cast; field_simp [hL0], Complex.exp_two_pi_mul_I]
  have hne : Complex.exp (Complex.I * (0 : ℝ)) ≠
      Complex.exp (Complex.I * ((2 * Real.pi / L : ℝ) : ℂ)) := by
    intro h
    have hre := congrArg Complex.re h
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.one_re,
      show Complex.I * ((2 * Real.pi / L : ℝ) : ℂ) = ((2 * Real.pi / L : ℝ) : ℂ) * Complex.I by
        ring, Complex.exp_ofReal_mul_I_re] at hre
    have hpos : (0 : ℝ) < 2 * Real.pi / L := by positivity
    have hle : 2 * Real.pi / L ≤ Real.pi := by
      have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hc : Real.cos (2 * Real.pi / L) ≤ Real.cos (Real.pi / L) := by
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hle (by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos])
    have hc0 : Real.cos (Real.pi / L) < 1 := by
      have hpl_pos : (0 : ℝ) < Real.pi / (2 * L) := by positivity
      have hsin_pos : 0 < Real.sin (Real.pi / (2 * L)) :=
        Real.sin_pos_of_pos_of_lt_pi hpl_pos (by
          have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
          rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
      rw [show Real.pi / (L : ℝ) = 2 * (Real.pi / (2 * L)) by ring, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (Real.pi / (2 * L)), sq_pos_of_pos hsin_pos]
    linarith
  have heig := hamiltonian_scarState_twoBodyIso hL colors 0 (2 * Real.pi / L) h1 h2
  rw [Real.cos_zero, Complex.ofReal_one, mul_one, Complex.ofReal_zero,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast] at heig
  have hne' : Complex.exp (Complex.I * 0) ≠ Complex.exp (Complex.I * (2 * Real.pi / L)) := by
    simpa [Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast] using hne
  refine ⟨mt (scarState_twoBodyBetheWeight_one_eq_zero_iff hL colors _ _).mp hne', ?_⟩
  rw [heig]; congr 1; ring

/-- Optimality of the isotropic two-body ground-state energy `-L + 2 - 2 cos(2π/L)` over all
nonvanishing momentum pairs $\theta_{1,2} = 2\pi k_{1,2} / L$
($e^{i\theta_1} \neq e^{i\theta_2}$). -/
theorem twoBodyIso_groundState_energy_le {L : ℕ} (hL : 2 ≤ L) (k₁ k₂ : ℤ)
    (hne : Complex.exp (Complex.I * (2 * Real.pi * k₁ / L)) ≠
      Complex.exp (Complex.I * (2 * Real.pi * k₂ / L))) :
    -(L : ℝ) + 2 - 2 * Real.cos (2 * Real.pi / L) ≤
      -(L : ℝ) + 4 - 2 * Real.cos (2 * Real.pi * k₁ / L) -
        2 * Real.cos (2 * Real.pi * k₂ / L) := by
  have hcos_le : ∀ k : ℤ, k % (L : ℤ) ≠ 0 →
      Real.cos (2 * Real.pi * k / L) ≤ Real.cos (2 * Real.pi / L) := fun k hr ↦ by
    have hLpos : (0 : ℤ) < L := by exact_mod_cast (by omega : 0 < L)
    set q := k / (L : ℤ); set r := k % (L : ℤ)
    have hr1 : (1 : ℝ) ≤ r := by
      exact_mod_cast (by have := Int.emod_nonneg k (ne_of_gt hLpos); omega : (1 : ℤ) ≤ r)
    have hrL : (r : ℝ) ≤ (L : ℝ) - 1 := by
      exact_mod_cast (Int.le_sub_one_of_lt (Int.emod_lt_of_pos k hLpos))
    have hk_eq : 2 * Real.pi * k / L = 2 * Real.pi * r / L + q * (2 * Real.pi) := by
      have hdiv : (k : ℝ) = (q : ℝ) * L + r := by
        exact_mod_cast (Int.mul_ediv_add_emod k L).symm |>.trans (by ring)
      have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
      rw [hdiv]; field_simp [hL0]; ring
    rw [hk_eq, Real.cos_add_int_mul_two_pi]
    have h2piL : (0 : ℝ) ≤ 2 * Real.pi / L := by positivity
    by_cases hle : 2 * Real.pi * r / L ≤ Real.pi
    · exact Real.cos_le_cos_of_nonneg_of_le_pi h2piL hle (by
        have h1 : 2 * Real.pi * (1 : ℝ) ≤ 2 * Real.pi * r :=
          mul_le_mul_of_nonneg_left hr1 (by positivity)
        have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ L)
        simpa using h2)
    · rw [← Real.cos_two_pi_sub]
      refine Real.cos_le_cos_of_nonneg_of_le_pi h2piL (by linarith) ?_
      have hL0 : (0 : ℝ) < L := by positivity
      rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hL0]
      have h1 : 2 * Real.pi * r ≤ 2 * Real.pi * ((L : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hrL (by positivity)
      linarith
  have hmod : k₁ % (L : ℤ) ≠ 0 ∨ k₂ % (L : ℤ) ≠ 0 := by
    by_contra hboth; push Not at hboth
    apply hne
    have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨q₁, hq₁⟩ := Int.dvd_of_emod_eq_zero hboth.1
    obtain ⟨q₂, hq₂⟩ := Int.dvd_of_emod_eq_zero hboth.2
    have h1 : Complex.exp (Complex.I * (2 * Real.pi * k₁ / L)) = 1 := by
      rw [show (k₁ : ℂ) = (L : ℂ) * q₁ by exact_mod_cast hq₁,
        show Complex.I * (2 * Real.pi * ((L : ℂ) * q₁) / L) = q₁ * (2 * Real.pi * Complex.I) by
          field_simp [hL0], Complex.exp_int_mul_two_pi_mul_I]
    have h2 : Complex.exp (Complex.I * (2 * Real.pi * k₂ / L)) = 1 := by
      rw [show (k₂ : ℂ) = (L : ℂ) * q₂ by exact_mod_cast hq₂,
        show Complex.I * (2 * Real.pi * ((L : ℂ) * q₂) / L) = q₂ * (2 * Real.pi * Complex.I) by
          field_simp [hL0], Complex.exp_int_mul_two_pi_mul_I]
    exact h1.trans h2.symm
  rcases hmod with h1 | h2
  · linarith [hcos_le k₁ h1, Real.cos_le_one (2 * Real.pi * k₂ / L)]
  · linarith [hcos_le k₂ h2, Real.cos_le_one (2 * Real.pi * k₁ / L)]

/-- Exact $O(1/L^2)$ thermodynamic-limit spectral gap above $-L$ (line 266):
$L^2 (2 - 2\cos(2\pi / L)) \to 4\pi^2$ as $L \to \infty$. -/
theorem tendsto_twoBodyIso_gap_mul_sq :
    Filter.Tendsto (fun L : ℕ ↦ (L : ℝ) ^ 2 * (2 - 2 * Real.cos (2 * Real.pi / L)))
      Filter.atTop (nhds (4 * Real.pi ^ 2)) := by
  have hsin : Filter.Tendsto (fun x : ℝ ↦ Real.sin x / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have hd := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)
    simp only [Real.sin_zero, Real.cos_zero, zero_add, sub_zero, smul_eq_mul] at hd
    exact hd.congr fun x ↦ by ring
  have hx : Filter.Tendsto (fun L : ℕ ↦ Real.pi / (L : ℝ))
      Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_ne_zero Real.pi_ne_zero hL0
  have hcomp := (hsin.comp hx).pow 2
  have hlim : Filter.Tendsto (fun L : ℕ ↦ 4 * Real.pi ^ 2 * (Real.sin (Real.pi / L) /
      (Real.pi / L)) ^ 2) Filter.atTop (nhds (4 * Real.pi ^ 2)) := by
    simpa using tendsto_const_nhds.mul hcomp
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcos : 2 - 2 * Real.cos (2 * Real.pi / L) = 4 * Real.sin (Real.pi / L) ^ 2 := by
    rw [show 2 * Real.pi / (L : ℝ) = 2 * (Real.pi / L) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (Real.pi / L)]
  rw [hcos]; field_simp [hL0, Real.pi_ne_zero]

end Papers.arxiv_2205_03425

end
