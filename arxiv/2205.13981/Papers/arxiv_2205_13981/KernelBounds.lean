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

public import Papers.arxiv_2205_13981.Kernel

import PaperLib.InformationTheory.Coding.PrimePowerCodes
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import TauCeti.Data.ZMod.MulCastHom

/-!
# Kernel Dimension Bounds, Theorem 13, Erratum 2, and Remark 15

Formalizes Section 4 (lines 660–813) of Minjia Shi, Shukai Wang, and Xiaoxiao Li,
*$\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear codes: rank and kernel* (`arXiv:2205.13981v1`):

1. **Bounds (`\label{l:12}`, `\label{Th:13}`(i))**: $\gamma + \delta \le \ker(C) \le
   \gamma + 2\delta$, $\ker(C) = \gamma + 2\delta$ if linear, and
   $\ker(C) = \gamma + 2\delta - \overline{k}$ for $0 \le \overline{k} \le \delta$.
2. **Erratum 2**: when $\delta + \gamma = \beta + \kappa$, every code of type
   $(\alpha, \beta; \gamma, \delta; \kappa)$ is linear with $\ker(C) = \gamma + 2\delta$,
   refuting literal Theorem 13(ii) for every prime $p > 2$.
3. **Remark 15**: standard-form codes with column $0$ of $S$ equal to $p - 1$
   on rows $< \overline{k}$ and $0$ in rows $\ge \overline{k}$.
4. **Repaired Theorem 13(ii) & Example (`\label{Th:13}`(ii))**: characterization via
   $1 \le \overline{k} \implies \delta + \gamma < \beta + \kappa$, `th13Mat`, and the
   $(\alpha, 9; 2, 5; 1)$ family over $\mathbb{Z}_3\mathbb{Z}_9$.

## Main declarations

* `Papers.arxiv_2205_13981.IsType.codeKernelDim_bounds`,
  `Papers.arxiv_2205_13981.IsType.codeKernelDim_eq_of_isLinearCodeSet`,
  `Papers.arxiv_2205_13981.IsType.exists_kbar_codeKernelDim`.
* `Papers.arxiv_2205_13981.IsType.isLinearCodeSet_of_add_eq`,
  `Papers.arxiv_2205_13981.IsType.codeKernelDim_eq_add_of_add_eq`,
  `Papers.arxiv_2205_13981.th13_nonvacuity`,
  `Papers.arxiv_2205_13981.th13_literal_counterexample`,
  `Papers.arxiv_2205_13981.th13_literal_disproof`,
  `Papers.arxiv_2205_13981.th13_literal_disproof_prime`.
* `Papers.arxiv_2205_13981.mem_additiveKernel_standardCode_of_rows_zero`,
  `Papers.arxiv_2205_13981.standardCode_zero_S_codeKernelDim_eq`,
  `Papers.arxiv_2205_13981.standardCode_rem15_codeKernelDim_eq`.
* `Papers.arxiv_2205_13981.th13Mat`,
  `Papers.arxiv_2205_13981.IsType.exists_codeKernelDim_eq_iff`,
  `Papers.arxiv_2205_13981.IsType.exists_codeKernelDim_eq`,
  `Papers.arxiv_2205_13981.th13_example_bounds`,
  `Papers.arxiv_2205_13981.th13_example_th13Mat`,
  `Papers.arxiv_2205_13981.th13_example_explicit_matrices`.

## Source correspondence (`main.tex`, lines 660–813)

* `\label{l:12}` (660–667): `IsType.codeKernelDim_bounds`,
  `IsType.codeKernelDim_eq_of_isLinearCodeSet`.
* `\label{Th:13}`(i) (669–673): `IsType.exists_kbar_codeKernelDim`.
* Literal `\label{Th:13}`(ii) refutation (674–676): `IsType.isLinearCodeSet_of_add_eq`,
  `th13_nonvacuity`, `th13_literal_counterexample`, `th13_literal_disproof`,
  `th13_literal_disproof_prime`.
* `\label{rem:15}` (800–813): `standardCode_zero_S_codeKernelDim_eq`,
  `standardCode_rem15_codeKernelDim_eq`.
* Repaired `\label{Th:13}`(ii) & Example (674–798): `th13Mat`,
  `IsType.exists_codeKernelDim_eq_iff`, `th13_example_bounds`, `th13_example_th13Mat`,
  `th13ExampleS12`–`th13ExampleS7`.

## Formalization Notes

* **Erratum 2** (`main.tex` 674–676, `\label{Th:13}`(ii)): when $\delta + \gamma = \beta + \kappa$
  ($s = 0$), every code of type $(\alpha, \beta; \gamma, \delta; \kappa)$ is linear with
  $\ker(C) = \gamma + 2\delta$, refuting literal Theorem 13(ii) for $\overline{k} \ge 1$. Adding
  $1 \le \overline{k} \implies \delta + \gamma < \beta + \kappa$ yields the repaired equivalence
  `IsType.exists_codeKernelDim_eq_iff`.
-/

public section

namespace Papers.arxiv_2205_13981

open Finset

private lemma zpZp2Word_nsmul_fst {p α β : ℕ} (n : ℕ) (w : ZpZp2Word p α β) (i : Fin α) :
    (n • w).1 i = (n : ZMod p) * w.1 i := by
  change n • w.1 i = _; rw [nsmul_eq_mul]

private lemma zpZp2Word_nsmul_snd {p α β : ℕ} (n : ℕ) (w : ZpZp2Word p α β) (j : Fin β) :
    (n • w).2 j = (n : ZMod (p ^ 2)) * w.2 j := by
  change n • w.2 j = _; rw [nsmul_eq_mul]

private lemma evalGen_single_left {p α β γ δ : ℕ} [Fact p.Prime]
    (u : Fin γ → ZpZp2Word p α β) (v : Fin δ → ZpZp2Word p α β) (i : Fin γ) :
    evalGen u v (Pi.single i 1, 0) = u i := by
  have hp : p.Prime := Fact.out
  simp only [evalGen_def, Pi.zero_apply, ZMod.val_zero, zero_smul, sum_const_zero, add_zero]
  rw [sum_eq_single i (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (mem_univ _) h)]
  simp [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt]

private lemma evalGen_single_right {p α β γ δ : ℕ} [Fact p.Prime]
    (u : Fin γ → ZpZp2Word p α β) (v : Fin δ → ZpZp2Word p α β) (j : Fin δ) :
    evalGen u v (0, Pi.single j 1) = v j := by
  have hp : p.Prime := Fact.out
  have hp2 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
  simp only [evalGen_def, Pi.zero_apply, ZMod.val_zero, zero_smul, sum_const_zero, zero_add]
  rw [sum_eq_single j (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (mem_univ _) h)]
  simp [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp2]

private lemma natCard_additiveKernel_eq {p α β : ℕ} [Fact p.Prime]
    (C : ZpZp2AdditiveCode p α β) :
    Nat.card (additiveKernel C) = p ^ codeKernelDim (zpZp2LinearCode C) := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩; classical
  let _ : Finite (ZpZp2Image p α β) := inferInstance
  let _ : Fintype (codeKernel (zpZp2LinearCode C)) := Fintype.ofFinite _
  let e : ↥(additiveKernel C) ≃ ↥(codeKernel (zpZp2LinearCode C)) := Equiv.ofBijective
    (fun u ↦ ⟨extGrayMap p α β u.1, extGrayMap_mem_codeKernel_iff_mem_additiveKernel.mpr u.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (extGrayMap_injective (congrArg Subtype.val h)), fun x ↦ by
      have hx : x.1 ∈ zpZp2LinearCode (additiveKernel C) := by
        rw [zpZp2LinearCode_additiveKernel]; exact x.2
      obtain ⟨u, hu, hu_eq⟩ := mem_zpZp2LinearCode_iff.mp hx
      exact ⟨⟨u, hu⟩, Subtype.ext hu_eq⟩⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod p) (V := codeKernel (zpZp2LinearCode C)),
    ZMod.card p, codeKernelDim_def]

private lemma zmod_sq_prime_mul_sub_one_sq {p : ℕ} (hp : 1 ≤ p) :
    ((p - 1 : ℕ) : ZMod (p ^ 2)) * (((p - 1 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) =
      (p : ZMod (p ^ 2)) := by
  have hnat : (p - 1) * ((p - 1) * p) + 2 * p ^ 2 = p ^ 2 * p + p := by zify [hp]; ring
  have hcast := congrArg (Nat.cast (R := ZMod (p ^ 2))) hnat
  push_cast at hcast
  rwa [← Nat.cast_pow, ZMod.natCast_self, mul_zero, zero_mul, add_zero, zero_add] at hcast

private lemma zmod_sq_prime_mul_eq_zero_iff_dvd {p : ℕ} [Fact p.Prime] (x : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * x = 0 ↔ p ∣ x.val := by
  have hp : p.Prime := Fact.out
  rw [ZMod.natCast_mul_eq_zero_iff p (sq p).symm hp.ne_zero x, ZMod.castHom_apply]
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [ZMod.cast_natCast (dvd_pow_self p (by decide)), ZMod.natCast_eq_zero_iff]

private lemma zmod_sq_prime_ne_zero {p : ℕ} [Fact p.Prime] : (p : ZMod (p ^ 2)) ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro h; rw [ZMod.natCast_eq_zero_iff] at h
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos h; nlinarith [hp.two_le]

private lemma zmod_sq_prime_mul_sub_one_ne_prime {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    (p : ZMod (p ^ 2)) * ((p - 1 : ℕ) : ZMod (p ^ 2)) ≠ (p : ZMod (p ^ 2)) := by
  have hp : p.Prime := Fact.out
  intro h
  have hsub : (p : ZMod (p ^ 2)) * ((p - 2 : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [show (p - 1 : ℕ) = (p - 2) + 1 by omega, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at h
    exact add_right_cancel (b := (p : ZMod (p ^ 2))) (by simpa [zero_add] using h)
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, sq] at hsub
  have hle : p ≤ p - 2 := Nat.le_of_dvd (by omega) ((Nat.mul_dvd_mul_iff_left hp.pos).mp hsub)
  omega

/-! ### 1. Lemma 12 and Theorem 13(i): Kernel dimension bounds -/

section KernelDimBounds

/-- **Lemma 12**: for any $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code
$\mathcal{C}$ of type $(\alpha, \beta; \gamma, \delta; \kappa)$, the kernel dimension of
$C = \Phi(\mathcal{C})$ satisfies $\gamma + \delta \le \ker(C) \le \gamma + 2\delta$. -/
theorem IsType.codeKernelDim_bounds {p α β γ δ κ : ℕ} [Fact p.Prime]
    {C : ZpZp2AdditiveCode p α β} (hC : IsType C γ δ κ) :
    γ + δ ≤ codeKernelDim (zpZp2LinearCode C) ∧
      codeKernelDim (zpZp2LinearCode C) ≤ γ + 2 * δ := by
  have hp : p.Prime := Fact.out
  let _ : Finite (ZpZp2Word p α β) := inferInstance
  let _ : Finite ↥C := Subtype.finite
  let _ : Finite ↥(arxiv_2205_13981.additiveKernel C) := Subtype.finite
  have h1 : p ^ (γ + δ) ≤ p ^ codeKernelDim (zpZp2LinearCode C) := by
    rw [← hC.natCard_pTorsionSubgroup_eq, ← natCard_additiveKernel_eq]
    exact Nat.card_le_card_of_injective
      (fun x ↦ ⟨x.1, pTorsionSubgroup_le_additiveKernel C x.2⟩) fun _ _ h ↦
        Subtype.ext (Subtype.mk.inj h)
  have h2 : p ^ codeKernelDim (zpZp2LinearCode C) ≤ p ^ (γ + 2 * δ) := by
    rw [← natCard_additiveKernel_eq, ← hC.natCard_eq]
    exact Nat.card_le_card_of_injective (fun x ↦ ⟨x.1, additiveKernel_le C x.2⟩) fun _ _ h ↦
      Subtype.ext (Subtype.mk.inj h)
  exact ⟨(Nat.pow_le_pow_iff_right hp.one_lt).mp h1, (Nat.pow_le_pow_iff_right hp.one_lt).mp h2⟩

/-- When $C = \Phi(\mathcal{C})$ is $\mathbb{Z}_p$-linear and $\mathcal{C}$ has type
$(\alpha, \beta; \gamma, \delta; \kappa)$, $\ker(C) = \gamma + 2\delta$. -/
theorem IsType.codeKernelDim_eq_of_isLinearCodeSet {p α β γ δ κ : ℕ} [Fact p.Prime]
    {C : ZpZp2AdditiveCode p α β} (hC : IsType C γ δ κ)
    (hlin : IsLinearCodeSet (zpZp2LinearCode C)) :
    codeKernelDim (zpZp2LinearCode C) = γ + 2 * δ := by
  have hp : p.Prime := Fact.out
  have hcarry := (isLinearCodeSet_zpZp2LinearCode_iff C).mp hlin
  have hker_eq : arxiv_2205_13981.additiveKernel C = C := by
    ext w; rw [mem_additiveKernel_iff]
    exact ⟨fun h ↦ h.1, fun hw ↦ ⟨hw, fun v hv ↦ hcarry w hw v hv⟩⟩
  have hpow : p ^ codeKernelDim (zpZp2LinearCode C) = p ^ (γ + 2 * δ) := by
    rw [← natCard_additiveKernel_eq, hker_eq, hC.natCard_eq]
  exact Nat.pow_right_injective hp.two_le hpow

/-- **Theorem 13(i)** (`\label{Th:13}`(i)): for any code $\mathcal{C}$ of type
$(\alpha, \beta; \gamma, \delta; \kappa)$, there exists $0 \le \overline{k} \le \delta$ such that
$\ker(\Phi(\mathcal{C})) = \gamma + 2\delta - \overline{k}$. -/
theorem IsType.exists_kbar_codeKernelDim {p α β γ δ κ : ℕ} [Fact p.Prime]
    {C : ZpZp2AdditiveCode p α β} (hC : IsType C γ δ κ) :
    ∃ kbar, kbar ≤ δ ∧ codeKernelDim (zpZp2LinearCode C) = γ + 2 * δ - kbar := by
  obtain ⟨hlo, hhi⟩ := hC.codeKernelDim_bounds
  exact ⟨γ + 2 * δ - codeKernelDim (zpZp2LinearCode C), by omega, by omega⟩

end KernelDimBounds

/-! ### 2. Erratum 2: Linearity when `δ + γ = β + κ` and literal Theorem 13(ii) disproof -/

section ErratumTwo

private lemma isLinearCodeSet_of_isMixedPermEquiv {p α β : ℕ} [Fact p.Prime]
    {C D : ZpZp2AdditiveCode p α β} (h : IsMixedPermEquiv C D)
    (hD : IsLinearCodeSet (zpZp2LinearCode D)) :
    IsLinearCodeSet (zpZp2LinearCode C) := by
  rw [isMixedPermEquiv_def] at h; obtain ⟨eX, eY, rfl⟩ := h
  obtain ⟨W, hW⟩ := (isLinearCodeSet_def _).mp hD
  let L := LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (imagePermEquiv (p := p) eX eY)
  refine (isLinearCodeSet_def _).mpr ⟨W.comap L.toLinearMap, ?_⟩; ext x
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe, ← SetLike.mem_coe, hW,
    zpZp2LinearCode_mixedReindex]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ L.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

private lemma torsion_y_mem_standardCode_of_add_eq {p α β γ δ κ : ℕ} [Fact p.Prime]
    (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ) (heq : δ + γ = β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p))
    (T₂ : Matrix (Fin κ) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (T₁ : Matrix (Fin (γ - κ)) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (S' : Matrix (Fin δ) (Fin (α - κ)) (ZMod p))
    (S : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod (p ^ 2)))
    (R : Matrix (Fin δ) (Fin (γ - κ)) (ZMod p))
    {y : Fin β → ZMod (p ^ 2)} (hy : ∀ j : Fin β, (p : ZMod (p ^ 2)) * y j = 0) :
    (0, y) ∈ standardCode hκα hκγ hβ T' T₂ T₁ S' S R := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  let C := standardCode hκα hκγ hβ T' T₂ T₁ S' S R
  let u := standardGenU hκα hκγ hβ T' T₂ T₁; let v := standardGenV hκα hκγ hβ S' S R
  choose b hb using fun y₃ ↦
    (ZMod.mem_range_primePowMulHom_iff (by decide) hp.ne_zero).mpr
      (hy (splitYEquiv hκγ hβ (Sum.inr y₃)))
  let w₀ : ZpZp2Word p α β := ∑ k : Fin δ, (p * (b k).val) • v k
  have hw₀_mem : w₀ ∈ C := sum_mem fun k _ ↦ C.nsmul_mem
    ((mem_standardCode_iff_exists_evalGen hκα hκγ hβ T' T₂ T₁ S' S R (v k)).mpr
      ⟨_, evalGen_single_right u v k⟩) _
  have hw₀_fst : w₀.1 = 0 := by
    ext i; rw [Prod.fst_sum, Finset.sum_apply]; exact sum_eq_zero fun k _ ↦ by simp
  have hw₀_Y₃ (y₃ : Fin δ) :
      w₀.2 (splitYEquiv hκγ hβ (Sum.inr y₃)) = y (splitYEquiv hκγ hβ (Sum.inr y₃)) := by
    rw [Prod.snd_sum, Finset.sum_apply]; simp_rw [zpZp2Word_nsmul_snd, v, standardGenV_y_inr]
    rw [sum_eq_single y₃ (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (mem_univ _) h)]
    simp only [ite_true, mul_one, ← hb y₃, ZMod.primePowMulHom_apply, Nat.add_one_sub_one,
      pow_one, ZMod.cast_eq_val, Nat.cast_mul]; ring
  have hw₀_mul (j : Fin β) : (p : ZMod (p ^ 2)) * w₀.2 j = 0 := by
    rw [Prod.snd_sum, Finset.sum_apply, mul_sum]; exact sum_eq_zero fun k _ ↦ by
      rw [zpZp2Word_nsmul_snd, Nat.cast_mul, ← mul_assoc, ← mul_assoc, ← Nat.cast_mul, ← sq,
        ZMod.natCast_self, zero_mul, zero_mul]
  choose a ha using fun y₂ ↦
    (ZMod.mem_range_primePowMulHom_iff (by decide) hp.ne_zero).mpr
      (by rw [mul_sub, hy _, hw₀_mul, sub_zero] :
        (p : ZMod (p ^ 2)) * (y (splitYEquiv hκγ hβ (Sum.inl (Sum.inr y₂))) -
          w₀.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inr y₂)))) = 0)
  let w₂ : ZpZp2Word p α β :=
    ∑ i₂ : Fin (γ - κ), (a i₂).val • u (splitRowEquiv hκγ (Sum.inr i₂))
  have hw₂_mem : w₂ ∈ C := sum_mem fun i₂ _ ↦ C.nsmul_mem
    ((mem_standardCode_iff_exists_evalGen hκα hκγ hβ T' T₂ T₁ S' S R _).mpr
      ⟨_, evalGen_single_left u v _⟩) _
  have hw₂_fst : w₂.1 = 0 := by
    ext i; rw [Prod.fst_sum, Finset.sum_apply]; exact sum_eq_zero fun i₂ _ ↦ by simp [u]
  have hw₂_Y₃ (y₃ : Fin δ) : w₂.2 (splitYEquiv hκγ hβ (Sum.inr y₃)) = 0 := by
    rw [Prod.snd_sum, Finset.sum_apply]; exact sum_eq_zero fun i₂ _ ↦ by simp [u]
  have hw₂_Y₂ (y₂ : Fin (γ - κ)) :
      w₂.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inr y₂))) =
        y (splitYEquiv hκγ hβ (Sum.inl (Sum.inr y₂))) -
          w₀.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inr y₂))) := by
    rw [Prod.snd_sum, Finset.sum_apply]
    simp_rw [zpZp2Word_nsmul_snd, u, standardGenU_inr_y_inl_inr]
    rw [sum_eq_single y₂ (fun i₂ _ hi₂ ↦ by simp [hi₂]) (fun h ↦ absurd (mem_univ _) h)]
    simp only [ite_true, ← ha y₂, ZMod.primePowMulHom_apply, Nat.add_one_sub_one, pow_one,
      ZMod.cast_eq_val, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt, Nat.cast_one,
      one_mul]
  have heq_word : w₀ + w₂ = (0, y) := by
    ext i
    · simp [hw₀_fst, hw₂_fst]
    · obtain ⟨⟨y₁ | y₂⟩ | y₃, rfl⟩ := (splitYEquiv hκγ hβ).surjective i
      · exact Fin.elim0 (Fin.cast (by omega : β - (γ - κ) - δ = 0) y₁)
      · simp [hw₂_Y₂ y₂]
      · simp [hw₀_Y₃ y₃, hw₂_Y₃ y₃]
  exact heq_word ▸ C.add_mem hw₀_mem hw₂_mem

/-- **Erratum 2 (linearity at the boundary `δ + γ = β + κ`)**: if $\mathcal{C}$ has type
$(\alpha, \beta; \gamma, \delta; \kappa)$ and $\delta + \gamma = \beta + \kappa$, then
$C = \Phi(\mathcal{C})$ is $\mathbb{Z}_p$-linear. -/
theorem IsType.isLinearCodeSet_of_add_eq {p α β γ δ κ : ℕ} [Fact p.Prime]
    {C : ZpZp2AdditiveCode p α β} (hC : IsType C γ δ κ) (heq : δ + γ = β + κ) :
    IsLinearCodeSet (zpZp2LinearCode C) := by
  obtain ⟨hκα, hκγ, hβ, T', T₂, T₁, S', S, R, hperm⟩ := hC.exists_isMixedPermEquiv_standardCode
  refine isLinearCodeSet_of_isMixedPermEquiv hperm ?_
  rw [isLinearCodeSet_zpZp2LinearCode_iff]; intro u _ v _
  have hfst0 : (p • carryP' p α β u v).1 = 0 := by ext i; simp
  rw [show p • carryP' p α β u v = (0, (p • carryP' p α β u v).2) from Prod.ext hfst0 rfl]
  refine torsion_y_mem_standardCode_of_add_eq hκα hκγ hβ heq T' T₂ T₁ S' S R fun j ↦ ?_
  simpa [zpZp2Word_nsmul_snd] using congrFun (congrArg Prod.snd (nsmul_nsmul_carryP'_eq_zero u v)) j

/-- If $\mathcal{C}$ has type $(\alpha, \beta; \gamma, \delta; \kappa)$ and
$\delta + \gamma = \beta + \kappa$, then $\ker(\Phi(\mathcal{C})) = \gamma + 2\delta$. -/
theorem IsType.codeKernelDim_eq_add_of_add_eq {p α β γ δ κ : ℕ} [Fact p.Prime]
    {C : ZpZp2AdditiveCode p α β} (hC : IsType C γ δ κ) (heq : δ + γ = β + κ) :
    codeKernelDim (zpZp2LinearCode C) = γ + 2 * δ :=
  hC.codeKernelDim_eq_of_isLinearCodeSet (hC.isLinearCodeSet_of_add_eq heq)

/-- Non-vacuity witness for `(1, 1; 1, 1; 1)` over $\mathbb{Z}_3\mathbb{Z}_9$ in
`th13_literal_counterexample`. -/
theorem th13_nonvacuity :
    ∃ C : ZpZp2AdditiveCode 3 1 1, SatisfiesTypeCond 1 1 1 1 1 ∧ IsType C 1 1 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨standardCode (le_refl 1) (le_refl 1) (by decide : 1 + 1 ≤ 1 + 1) 0 0 0 0 0 0,
    by simp [satisfiesTypeCond_iff],
    standardCode_isType (le_refl 1) (le_refl 1) (by decide : 1 + 1 ≤ 1 + 1) 0 0 0 0 0 0⟩

/-- Explicit counterexample to literal Theorem 13(ii) (`\label{Th:13}`(ii)) at type
$(1, 1; 1, 1; 1)$ over $\mathbb{Z}_3\mathbb{Z}_9$ with $\overline{k} = 1$. -/
theorem th13_literal_counterexample :
    0 < 1 ∧ SatisfiesTypeCond 1 1 1 1 1 ∧ 1 ≤ 1 ∧
      ¬ ∃ C : ZpZp2AdditiveCode 3 1 1,
        IsType C 1 1 1 ∧ codeKernelDim (zpZp2LinearCode C) = 1 + 2 * 1 - 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨by decide, by simp [satisfiesTypeCond_iff], le_refl 1, fun ⟨C, hC, hker⟩ ↦ ?_⟩
  have hlin := hC.codeKernelDim_eq_add_of_add_eq (by decide : 1 + 1 = 1 + 1); omega

/-- **Erratum 2 (disproof of literal Theorem 13(ii))**: the literal statement of Theorem 13(ii)
(`\label{Th:13}`(ii), lines 674–676) across primes $p > 2$ is false at $p = 3$ and type
$(1, 1; 1, 1; 1)$ with $\overline{k} = 1$. -/
theorem th13_literal_disproof :
    ¬ ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ α β γ δ κ kbar : ℕ,
      0 < α → 0 < β → 0 < γ → 0 < δ → 0 < κ →
      SatisfiesTypeCond α β γ δ κ → kbar ≤ δ →
      ∃ C : ZpZp2AdditiveCode p α β,
        IsType C γ δ κ ∧ codeKernelDim (zpZp2LinearCode C) = γ + 2 * δ - kbar := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨C, hC, hker⟩ := h 3 (by decide : 2 < 3) 1 1 1 1 1 1 Nat.one_pos Nat.one_pos
    Nat.one_pos Nat.one_pos Nat.one_pos (by simp [satisfiesTypeCond_iff]) (le_refl 1)
  have hlin := hC.codeKernelDim_eq_add_of_add_eq (by decide : 1 + 1 = 1 + 1); omega

/-- **Erratum 2 (per-prime disproof of literal Theorem 13(ii))**: for every prime $p$, the
literal statement of Theorem 13(ii) fails at type $(1, 1; 1, 1; 1)$ with $\overline{k} = 1$. -/
theorem th13_literal_disproof_prime {p : ℕ} [Fact p.Prime] :
    ¬ ∀ α β γ δ κ kbar : ℕ,
      0 < α → 0 < β → 0 < γ → 0 < δ → 0 < κ →
      SatisfiesTypeCond α β γ δ κ → kbar ≤ δ →
      ∃ C : ZpZp2AdditiveCode p α β,
        IsType C γ δ κ ∧ codeKernelDim (zpZp2LinearCode C) = γ + 2 * δ - kbar := by
  intro h
  obtain ⟨C, hC, hker⟩ := h 1 1 1 1 1 1 Nat.one_pos Nat.one_pos Nat.one_pos Nat.one_pos
    Nat.one_pos (by simp [satisfiesTypeCond_iff]) (le_refl 1)
  have hlin := hC.codeKernelDim_eq_add_of_add_eq (by decide : 1 + 1 = 1 + 1); omega

end ErratumTwo

/-! ### 3. Remark 15: General standard-form construction and kernel characterization -/

section RemarkFifteen

private lemma evalGen_standard_x_inl {p α β γ δ κ : ℕ} [Fact p.Prime]
    (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p)) (S' : Matrix (Fin δ) (Fin (α - κ)) (ZMod p))
    (S : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod (p ^ 2)))
    (c : (Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2))) (x₁ : Fin κ) :
    (evalGen (standardGenU hκα hκγ hβ T' 0 0) (standardGenV hκα hκγ hβ S' S 0) c).1
        (splitXEquiv hκα (Sum.inl x₁)) = c.1 (splitRowEquiv hκγ (Sum.inl x₁)) := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  rw [evalGen_def, Prod.fst_add, Prod.fst_sum, Prod.fst_sum, Pi.add_apply, Finset.sum_apply,
    Finset.sum_apply]
  simp_rw [zpZp2Word_nsmul_fst, standardGenV_x_inl, mul_zero, sum_const_zero, add_zero]
  rw [← Equiv.sum_comp (splitRowEquiv hκγ), Fintype.sum_sum_type]
  simp [standardGenU_inr_x, standardGenU_inl_x_inl]

private lemma evalGen_standard_y_inl_inl {p α β γ δ κ : ℕ} [Fact p.Prime]
    (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p)) (S' : Matrix (Fin δ) (Fin (α - κ)) (ZMod p))
    (S : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod (p ^ 2)))
    (c : (Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2))) (y₁ : Fin (β - (γ - κ) - δ)) :
    (evalGen (standardGenU hκα hκγ hβ T' 0 0) (standardGenV hκα hκγ hβ S' S 0) c).2
        (splitYEquiv hκγ hβ (Sum.inl (Sum.inl y₁))) = ∑ j : Fin δ, c.2 j * S j y₁ := by
  have hp : p.Prime := Fact.out; have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [evalGen_def, Prod.snd_add, Prod.snd_sum, Prod.snd_sum, Pi.add_apply, Finset.sum_apply,
    Finset.sum_apply]; simp_rw [zpZp2Word_nsmul_snd]
  have hu0 : ∑ r : Fin γ, ((c.1 r).val : ZMod (p ^ 2)) *
      (standardGenU hκα hκγ hβ T' 0 0 r).2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inl y₁))) = 0 := by
    rw [← Equiv.sum_comp (splitRowEquiv hκγ), Fintype.sum_sum_type]
    simp [standardGenU_inl_y_inl_inl, standardGenU_inr_y_inl_inl]
  rw [hu0, zero_add]; simp [standardGenV_y_inl_inl]

private lemma evalGen_standard_y_inl_inr {p α β γ δ κ : ℕ} [Fact p.Prime]
    (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p)) (S' : Matrix (Fin δ) (Fin (α - κ)) (ZMod p))
    (S : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod (p ^ 2)))
    (c : (Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2))) (y₂ : Fin (γ - κ)) :
    (evalGen (standardGenU hκα hκγ hβ T' 0 0) (standardGenV hκα hκγ hβ S' S 0) c).2
        (splitYEquiv hκγ hβ (Sum.inl (Sum.inr y₂))) =
      ZMod.primePowMulHom p 2 (by decide) (c.1 (splitRowEquiv hκγ (Sum.inr y₂))) := by
  have hp : p.Prime := Fact.out
  rw [evalGen_def, Prod.snd_add, Prod.snd_sum, Prod.snd_sum, Pi.add_apply, Finset.sum_apply,
    Finset.sum_apply]
  simp_rw [zpZp2Word_nsmul_snd]
  have hv0 : ∑ j : Fin δ, ((c.2 j).val : ZMod (p ^ 2)) *
      (standardGenV hκα hκγ hβ S' S 0 j).2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inr y₂))) = 0 := by
    simp [standardGenV_y_inl_inr]
  rw [hv0, add_zero, ← Equiv.sum_comp (splitRowEquiv hκγ), Fintype.sum_sum_type]
  simp only [standardGenU_inl_y_inl_inr, mul_zero, sum_const_zero, zero_add,
    standardGenU_inr_y_inl_inr, mul_ite, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [ZMod.primePowMulHom_apply, Nat.add_one_sub_one, pow_one, ZMod.cast_eq_val,
    ZMod.primePowMulHom_apply, Nat.add_one_sub_one, pow_one, ZMod.cast_eq_val,
    ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt, Nat.cast_one, one_mul]

private lemma evalGen_standard_y_inr {p α β γ δ κ : ℕ} [Fact p.Prime]
    (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p)) (S' : Matrix (Fin δ) (Fin (α - κ)) (ZMod p))
    (S : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod (p ^ 2)))
    (c : (Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2))) (y₃ : Fin δ) :
    (evalGen (standardGenU hκα hκγ hβ T' 0 0) (standardGenV hκα hκγ hβ S' S 0) c).2
        (splitYEquiv hκγ hβ (Sum.inr y₃)) = c.2 y₃ := by
  have hp : p.Prime := Fact.out; have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [evalGen_def, Prod.snd_add, Prod.snd_sum, Prod.snd_sum, Pi.add_apply, Finset.sum_apply,
    Finset.sum_apply]; simp_rw [zpZp2Word_nsmul_snd]
  have hu0 : ∑ r : Fin γ, ((c.1 r).val : ZMod (p ^ 2)) *
      (standardGenU hκα hκγ hβ T' 0 0 r).2 (splitYEquiv hκγ hβ (Sum.inr y₃)) = 0 := by
    rw [← Equiv.sum_comp (splitRowEquiv hκγ), Fintype.sum_sum_type]
    simp [standardGenU_inl_y_inr, standardGenU_inr_y_inr]
  rw [hu0, zero_add]; simp [standardGenV_y_inr]

/-- Sufficient condition for additive-kernel membership in a Remark 15 standard-form code: if
rows $j \ge \overline{k}$ of $S$ vanish and $p \mid c_{2, j}$ for all $j < \overline{k}$, then
`evalGen u v c` lies in `additiveKernel`. -/
theorem mem_additiveKernel_standardCode_of_rows_zero {p α β γ δ κ kbar : ℕ} [Fact p.Prime]
    (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p)) (S' : Matrix (Fin δ) (Fin (α - κ)) (ZMod p))
    (S : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod (p ^ 2)))
    (hrows : ∀ j : Fin δ, ∀ y₁ : Fin (β - (γ - κ) - δ), kbar ≤ j.1 → S j y₁ = 0)
    {c : (Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2))}
    (hc : ∀ j : Fin δ, j.1 < kbar → p ∣ (c.2 j).val) :
    evalGen (standardGenU hκα hκγ hβ T' 0 0) (standardGenV hκα hκγ hβ S' S 0) c ∈
      additiveKernel (standardCode hκα hκγ hβ T' 0 0 S' S 0) := by
  have hp : p.Prime := Fact.out
  let C := standardCode hκα hκγ hβ T' 0 0 S' S 0
  let u := standardGenU hκα hκγ hβ T' 0 0; let v := standardGenV hκα hκγ hβ S' S 0
  let w := evalGen u v c
  have hwC : w ∈ C := (mem_standardCode_iff_exists_evalGen hκα hκγ hβ T' 0 0 S' S 0 w).mpr ⟨c, rfl⟩
  rw [mem_additiveKernel_iff]; refine ⟨hwC, fun v' _ ↦ ?_⟩; rw [mem_standardCode_iff_exists_evalGen]
  let a : Fin δ → ZMod p := fun j ↦ if kbar ≤ j.1 then ((p - 1 : ℕ) : ZMod p) *
    carryBit p (w.2 (splitYEquiv hκγ hβ (Sum.inr j))) (v'.2 (splitYEquiv hκγ hβ (Sum.inr j)))
    else 0
  let d₂ : Fin δ → ZMod (p ^ 2) := fun j ↦ ZMod.primePowMulHom p 2 (by decide) (a j)
  refine ⟨(0, d₂), ?_⟩
  ext col
  · rw [evalGen_def, Prod.fst_add, Prod.fst_sum, Prod.fst_sum, Pi.add_apply, Finset.sum_apply,
      Finset.sum_apply, sum_eq_zero fun r _ ↦ by simp, zero_add, zpZp2Word_nsmul_fst,
      carryP'_apply_fst, Pi.zero_apply, mul_zero]
    refine sum_eq_zero fun j _ ↦ ?_
    obtain ⟨q, hq⟩ := (zmod_sq_prime_mul_eq_zero_iff_dvd _).mp
      ((ZMod.mem_range_primePowMulHom_iff (by decide) hp.ne_zero).mp ⟨a j, rfl⟩)
    rw [zpZp2Word_nsmul_fst, hq, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
  · rw [zpZp2Word_nsmul_snd, carryP'_apply_snd]
    obtain ⟨⟨y₁ | y₂⟩ | y₃, rfl⟩ := (splitYEquiv hκγ hβ).surjective col
    · rw [evalGen_standard_y_inl_inl]
      have hLHS : ∑ j : Fin δ, d₂ j * S j y₁ = 0 := sum_eq_zero fun j _ ↦ by
        by_cases hj : kbar ≤ j.1
        · rw [hrows j y₁ hj, mul_zero]
        · simp [d₂, a, hj]
      have hmul0 : (p : ZMod (p ^ 2)) * w.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inl y₁))) = 0 := by
        dsimp only [w]; rw [evalGen_standard_y_inl_inl, mul_sum]
        refine sum_eq_zero fun j _ ↦ ?_
        by_cases hj : kbar ≤ j.1
        · rw [hrows j y₁ hj, mul_zero, mul_zero]
        · rw [← mul_assoc, (zmod_sq_prime_mul_eq_zero_iff_dvd _).mpr
            (hc j (Nat.lt_of_not_ge hj)), zero_mul]
      rw [hLHS, carryBit_eq_zero_of_mul_eq_zero_left hmul0]; simp
    · rw [evalGen_standard_y_inl_inr]; simp only [Pi.zero_apply, map_zero]
      have hmul0 : (p : ZMod (p ^ 2)) * w.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inr y₂))) = 0 := by
        dsimp only [w]; rw [evalGen_standard_y_inl_inr]
        exact (ZMod.mem_range_primePowMulHom_iff (by decide) hp.ne_zero).mp
          ⟨c.1 (splitRowEquiv hκγ (Sum.inr y₂)), rfl⟩
      rw [carryBit_eq_zero_of_mul_eq_zero_left hmul0]; simp
    · rw [evalGen_standard_y_inr]; dsimp only [d₂, a]
      by_cases hj : kbar ≤ y₃.1
      · simp only [hj, ↓reduceIte, ZMod.primePowMulHom_mul]
        have hcast : (((((p - 1 : ℕ) : ZMod p)).cast : ZMod (p ^ 2))) =
            ((p - 1 : ℕ) : ZMod (p ^ 2)) := by
          rw [ZMod.cast_eq_val, ZMod.val_natCast_of_lt (Nat.sub_lt hp.pos Nat.one_pos)]
        rw [hcast, ZMod.primePowMulHom_apply, Nat.add_one_sub_one, pow_one, ZMod.cast_eq_val]
        ring
      · have hmul0 : (p : ZMod (p ^ 2)) * w.2 (splitYEquiv hκγ hβ (Sum.inr y₃)) = 0 := by
          dsimp only [w]; rw [evalGen_standard_y_inr]
          exact (zmod_sq_prime_mul_eq_zero_iff_dvd _).mpr (hc y₃ (Nat.lt_of_not_ge hj))
        rw [carryBit_eq_zero_of_mul_eq_zero_left hmul0]; simp [hj]

/-- Setting $S = 0$ (and $T_1 = T_2 = 0$, $R = 0$) in `standardCode` yields a $\mathbb{Z}_p$-linear
code with kernel dimension $\gamma + 2\delta$ for every prime $p$ and every
$s = \beta - (\gamma - \kappa) - \delta \ge 0$. -/
theorem standardCode_zero_S_codeKernelDim_eq {p α β γ δ κ : ℕ} [Fact p.Prime]
    (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p)) (S' : Matrix (Fin δ) (Fin (α - κ)) (ZMod p)) :
    codeKernelDim (zpZp2LinearCode (standardCode hκα hκγ hβ T' 0 0 S' 0 0)) = γ + 2 * δ := by
  have hp : p.Prime := Fact.out
  let C := standardCode hκα hκγ hβ T' 0 0 S' 0 0
  have hker_eq : additiveKernel C = C := by
    refine le_antisymm (additiveKernel_le C) fun w hw ↦ ?_
    obtain ⟨c, rfl⟩ := (mem_standardCode_iff_exists_evalGen hκα hκγ hβ T' 0 0 S' 0 0 w).mp hw
    exact mem_additiveKernel_standardCode_of_rows_zero (kbar := 0) hκα hκγ hβ T' S' 0
      (fun _ _ _ ↦ rfl) (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
  have hpow : p ^ codeKernelDim (zpZp2LinearCode C) = p ^ (γ + 2 * δ) := by
    rw [← natCard_additiveKernel_eq, hker_eq,
      (standardCode_isType hκα hκγ hβ T' 0 0 S' 0 0).natCard_eq]
  exact Nat.pow_right_injective hp.two_le hpow

private lemma mem_additiveKernel_standardCode_rem15_iff {p α β γ δ κ kbar : ℕ} [Fact p.Prime]
    (hp2 : 2 < p) (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ) (hs : 0 < β - (γ - κ) - δ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p)) (S' : Matrix (Fin δ) (Fin (α - κ)) (ZMod p))
    (S : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod (p ^ 2)))
    (hcol0 : ∀ j : Fin δ, j.1 < kbar → S j ⟨0, hs⟩ = ((p - 1 : ℕ) : ZMod (p ^ 2)))
    (hrows : ∀ j : Fin δ, ∀ y₁ : Fin (β - (γ - κ) - δ), kbar ≤ j.1 → S j y₁ = 0)
    (c : (Fin γ → ZMod p) × (Fin δ → ZMod (p ^ 2))) :
    evalGen (standardGenU hκα hκγ hβ T' 0 0) (standardGenV hκα hκγ hβ S' S 0) c ∈
        additiveKernel (standardCode hκα hκγ hβ T' 0 0 S' S 0) ↔
      ∀ j : Fin δ, j.1 < kbar → p ∣ (c.2 j).val := by
  have hp : p.Prime := Fact.out
  let C := standardCode hκα hκγ hβ T' 0 0 S' S 0
  let u := standardGenU hκα hκγ hβ T' 0 0; let v := standardGenV hκα hκγ hβ S' S 0
  refine ⟨fun hw j₁ hj₁ ↦ ?_, mem_additiveKernel_standardCode_of_rows_zero hκα hκγ hβ T' S' S hrows⟩
  by_contra hndvd
  let c' : ZpZp2Word p α β := (p - 1) • v j₁
  have hv_mem : v j₁ ∈ C := (mem_standardCode_iff_exists_evalGen hκα hκγ hβ T' 0 0 S' S 0
    (v j₁)).mpr ⟨_, evalGen_single_right u v j₁⟩
  have hq_mem : p • carryP' p α β (evalGen u v c) c' ∈ C :=
    (mem_additiveKernel_iff.mp hw).2 c' (C.nsmul_mem hv_mem (p - 1))
  obtain ⟨d, hd⟩ := (mem_standardCode_iff_exists_evalGen hκα hκγ hβ T' 0 0 S' S 0 _).mp hq_mem
  have hd₂_ne : ∀ y₃ : Fin δ, y₃ ≠ j₁ → d.2 y₃ = 0 := fun y₃ hy₃ ↦ by
    have hc'_y₃ : c'.2 (splitYEquiv hκγ hβ (Sum.inr y₃)) = 0 := by simp [c', v, hy₃.symm]
    have hcoord := congrFun (congrArg Prod.snd hd) (splitYEquiv hκγ hβ (Sum.inr y₃))
    rw [evalGen_standard_y_inr, zpZp2Word_nsmul_snd, carryP'_apply_snd, hc'_y₃,
      carryBit_zero_right] at hcoord
    simpa using hcoord
  have hd₂_j₁ : d.2 j₁ = (p : ZMod (p ^ 2)) * ((p - 1 : ℕ) : ZMod (p ^ 2)) := by
    have hc'_j₁ : c'.2 (splitYEquiv hκγ hβ (Sum.inr j₁)) = ((p - 1 : ℕ) : ZMod (p ^ 2)) := by
      simp [c', v]
    have hrem1 : 0 < (c.2 j₁).val % p := Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hndvd)
    have hrem2 : (((p - 1 : ℕ) : ZMod (p ^ 2)).val) % p = p - 1 := by
      rw [ZMod.val_natCast_of_lt (by nlinarith [hp.two_le, Nat.sub_le p 1]),
        Nat.mod_eq_of_lt (by omega)]
    have hcb : carryBit p ((evalGen u v c).2 (splitYEquiv hκγ hβ (Sum.inr j₁)))
        (c'.2 (splitYEquiv hκγ hβ (Sum.inr j₁))) = 1 := by
      rw [evalGen_standard_y_inr, hc'_j₁, carryBit_def]
      simp only [hrem2, show p ≤ (c.2 j₁).val % p + (p - 1) by omega, ↓reduceIte]
    have hcoord := congrFun (congrArg Prod.snd hd) (splitYEquiv hκγ hβ (Sum.inr j₁))
    rwa [evalGen_standard_y_inr, zpZp2Word_nsmul_snd, carryP'_apply_snd, hcb,
      ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt, Nat.cast_one, mul_one] at hcoord
  have hcol := congrFun (congrArg Prod.snd hd) (splitYEquiv hκγ hβ (Sum.inl (Sum.inl ⟨0, hs⟩)))
  rw [evalGen_standard_y_inl_inl, sum_eq_single j₁ (fun j _ hj ↦ by rw [hd₂_ne j hj, zero_mul])
      (fun h ↦ absurd (mem_univ _) h), hd₂_j₁, hcol0 j₁ hj₁, mul_assoc,
    mul_comm (p : ZMod (p ^ 2)) _, mul_assoc, zmod_sq_prime_mul_sub_one_sq hp.one_lt.le,
    zpZp2Word_nsmul_snd, carryP'_apply_snd, carryBit_def] at hcol
  split_ifs at hcol
  · rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt, Nat.cast_one, mul_one] at hcol
    exact zmod_sq_prime_mul_sub_one_ne_prime hp2 hcol.symm
  · rw [ZMod.val_zero, Nat.cast_zero, mul_zero, mul_zero] at hcol
    exact zmod_sq_prime_ne_zero hcol

private lemma natCard_zmod_sq_dvd_sub {p : ℕ} [Fact p.Prime] (P : Prop) [Decidable P] :
    Nat.card {x : ZMod (p ^ 2) // P → p ∣ x.val} = if P then p else p ^ 2 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  by_cases hP : P
  · let e : {x : ZMod (p ^ 2) // P → p ∣ x.val} ≃ ZMod p :=
      { toFun := fun x ↦ ((x.1.val / p : ℕ) : ZMod p)
        invFun := fun a ↦ ⟨ZMod.primePowMulHom p 2 (by decide) a, fun _ ↦
          (zmod_sq_prime_mul_eq_zero_iff_dvd _).mp
            ((ZMod.mem_range_primePowMulHom_iff (by decide) hp.ne_zero).mp ⟨a, rfl⟩)⟩
        left_inv := fun x ↦ Subtype.ext <| by
          have hdiv : x.1.val / p < p := Nat.div_lt_of_lt_mul (by simpa [sq] using x.1.val_lt)
          change ZMod.primePowMulHom p 2 (by decide) ((x.1.val / p : ℕ) : ZMod p) = x.1
          rw [ZMod.primePowMulHom_apply, Nat.add_one_sub_one, pow_one, ZMod.cast_eq_val,
            ZMod.val_natCast_of_lt hdiv, ← Nat.cast_mul, Nat.div_mul_cancel (x.2 hP),
            ZMod.natCast_zmod_val]
        right_inv := fun a ↦ by
          have hmul : a.val * p < p ^ 2 := by
            rw [sq]; exact Nat.mul_lt_mul_of_pos_right a.val_lt hp.pos
          change ((ZMod.primePowMulHom p 2 (by decide) a).val / p : ℕ) = a
          rw [ZMod.primePowMulHom_apply, Nat.add_one_sub_one, pow_one, ZMod.cast_eq_val,
            ← Nat.cast_mul, ZMod.val_natCast_of_lt hmul, Nat.mul_div_cancel _ hp.pos,
            ZMod.natCast_zmod_val] }
    have hc := Nat.card_congr e; rw [Nat.card_zmod] at hc; simpa [hP] using hc
  · simp [hP]

/-- **Remark 15**: for any prime $p > 2$, $\overline{k} \le \delta$,
$s = \beta - (\gamma - \kappa) - \delta > 0$, and matrices $T'$, $S'$, $S$ where column $0$ of
$S$ equals $p - 1$ in rows $j < \overline{k}$ and rows $j \ge \overline{k}$ of $S$ are zero,
the standard-form code with $T_1 = T_2 = 0$ and $R = 0$ has
$\ker(\Phi(\mathcal{C})) = \gamma + 2\delta - \overline{k}$. -/
theorem standardCode_rem15_codeKernelDim_eq {p α β γ δ κ kbar : ℕ} [Fact p.Prime]
    (hp2 : 2 < p) (hkδ : kbar ≤ δ) (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (hs : 0 < β - (γ - κ) - δ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p)) (S' : Matrix (Fin δ) (Fin (α - κ)) (ZMod p))
    (S : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod (p ^ 2)))
    (hcol0 : ∀ j : Fin δ, j.1 < kbar → S j ⟨0, hs⟩ = ((p - 1 : ℕ) : ZMod (p ^ 2)))
    (hrows : ∀ j : Fin δ, ∀ y₁ : Fin (β - (γ - κ) - δ), kbar ≤ j.1 → S j y₁ = 0) :
    codeKernelDim (zpZp2LinearCode (standardCode hκα hκγ hβ T' 0 0 S' S 0)) =
      γ + 2 * δ - kbar := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let C := standardCode hκα hκγ hβ T' 0 0 S' S 0
  let u := standardGenU hκα hκγ hβ T' 0 0; let v := standardGenV hκα hκγ hβ S' S 0
  let hb := standardCode_isGeneratorBasis hκα hκγ hβ T' 0 0 S' S 0
  let Dom := (Fin γ → ZMod p) × ∀ j : Fin δ, {x : ZMod (p ^ 2) // j.1 < kbar → p ∣ x.val}
  have hiff := mem_additiveKernel_standardCode_rem15_iff hp2 hκα hκγ hβ hs T' S' S hcol0 hrows
  let e : ↥(additiveKernel C) ≃ Dom :=
    { toFun := fun w ↦
        let c := hb.addEquiv ⟨w.1, additiveKernel_le C w.2⟩
        have hmem : evalGen u v c ∈ additiveKernel C := by
          have heq : evalGen u v c = w.1 := by rw [← hb.addEquiv_symm_coe]; simp [c]
          rw [heq]; exact w.2
        (c.1, fun j ↦ ⟨c.2 j, (hiff c).mp hmem j⟩)
      invFun := fun ⟨c₁, f⟩ ↦ ⟨evalGen u v (c₁, fun j ↦ (f j).1),
        (hiff (c₁, fun j ↦ (f j).1)).mpr fun j hj ↦ (f j).2 hj⟩
      left_inv := fun w ↦ Subtype.ext <| by
        change evalGen u v (hb.addEquiv ⟨w.1, additiveKernel_le C w.2⟩) = w.1
        rw [← hb.addEquiv_symm_coe]; simp
      right_inv := fun ⟨c₁, f⟩ ↦ by
        have heq : hb.addEquiv ⟨evalGen u v (c₁, fun j ↦ (f j).1),
            (mem_standardCode_iff_exists_evalGen hκα hκγ hβ T' 0 0 S' S 0 _).mpr ⟨_, rfl⟩⟩ =
            (c₁, fun j ↦ (f j).1) := by
          apply hb.addEquiv.symm.injective; apply Subtype.ext
          rw [AddEquiv.symm_apply_apply, hb.addEquiv_symm_coe]
        ext j
        · exact congrFun (congrArg Prod.fst heq) j
        · exact congrFun (congrArg Prod.snd heq) j }
  have hcard1 : #{j : Fin δ | j.1 < kbar} = kbar := by
    let eidx : {j : Fin δ // j.1 < kbar} ≃ Fin kbar :=
      ⟨fun j ↦ ⟨j.1.1, j.2⟩, fun i ↦ ⟨⟨i.1, lt_of_lt_of_le i.isLt hkδ⟩, i.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Fintype.card_subtype, Fintype.card_congr eidx, Fintype.card_fin]
  have hcard2 : #{j : Fin δ | ¬ j.1 < kbar} = δ - kbar := by
    have hsum := card_filter_add_card_filter_not (s := univ) (fun j : Fin δ ↦ j.1 < kbar)
    rw [card_univ, Fintype.card_fin, hcard1] at hsum; omega
  have hcard : Nat.card (additiveKernel C) = p ^ (γ + 2 * δ - kbar) := by
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
      Fintype.card_fin, Nat.card_pi]
    simp_rw [natCard_zmod_sq_dvd_sub]
    rw [prod_ite, prod_const, prod_const, hcard1, hcard2, ← pow_mul, ← pow_add, ← pow_add]
    congr 1; omega
  rw [natCard_additiveKernel_eq] at hcard
  exact Nat.pow_right_injective hp.two_le hcard

end RemarkFifteen

/-! ### 4. Repaired Theorem 13(ii), `th13Mat`, and Example `(α, 9; 2, 5; 1)` -/

section TheoremThirteenAndExample

/-- The $\delta \times s$ block matrix $S_k$ of Theorem 13(ii), whose first $\overline{k}$ rows
have every entry equal to $p - 1 \in \mathbb{Z}_{p^2}$ and whose remaining rows are zero. -/
def th13Mat (p δ kbar s : ℕ) : Matrix (Fin δ) (Fin s) (ZMod (p ^ 2)) :=
  fun j _ ↦ if j.1 < kbar then ((p - 1 : ℕ) : ZMod (p ^ 2)) else 0

theorem th13Mat_def (p δ kbar s : ℕ) :
    th13Mat p δ kbar s = fun j _ ↦ if j.1 < kbar then ((p - 1 : ℕ) : ZMod (p ^ 2)) else 0 :=
  (rfl)

@[simp, grind =]
theorem th13Mat_apply (p δ kbar s : ℕ) (j : Fin δ) (y : Fin s) :
    th13Mat p δ kbar s j y = if j.1 < kbar then ((p - 1 : ℕ) : ZMod (p ^ 2)) else 0 :=
  (rfl)

theorem th13Mat_zero (p δ s : ℕ) : th13Mat p δ 0 s = 0 := by ext j y; simp [th13Mat_apply]

/-- **Repaired Theorem 13(ii)** (`\label{Th:13}`(ii)): for any prime $p > 2$, type parameters
satisfying condition `(1)`, and $0 \le \overline{k} \le \delta$, there exists a
$\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code of type $(\alpha, \beta; \gamma, \delta; \kappa)$
with $\ker(\Phi(\mathcal{C})) = \gamma + 2\delta - \overline{k}$ if and only if
$1 \le \overline{k} \implies \delta + \gamma < \beta + \kappa$. -/
theorem IsType.exists_codeKernelDim_eq_iff {p α β γ δ κ kbar : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (htype : SatisfiesTypeCond α β γ δ κ) (hkδ : kbar ≤ δ) :
    (∃ C : ZpZp2AdditiveCode p α β,
      IsType C γ δ κ ∧ codeKernelDim (zpZp2LinearCode C) = γ + 2 * δ - kbar) ↔
      (1 ≤ kbar → δ + γ < β + κ) := by
  rw [satisfiesTypeCond_iff] at htype
  obtain ⟨_, _, hβ, hmin⟩ := htype
  have hκα : κ ≤ α := le_trans hmin (min_le_left α γ)
  have hκγ : κ ≤ γ := le_trans hmin (min_le_right α γ)
  constructor
  · rintro ⟨C, hC, hker⟩ hkbar; by_contra hnot
    have hlin := hC.codeKernelDim_eq_add_of_add_eq (by omega : δ + γ = β + κ); omega
  · intro hstrict
    by_cases hk0 : kbar = 0
    · subst hk0
      refine ⟨standardCode hκα hκγ hβ 0 0 0 0 0 0,
        standardCode_isType hκα hκγ hβ 0 0 0 0 0 0, ?_⟩
      simpa using standardCode_zero_S_codeKernelDim_eq hκα hκγ hβ 0 0
    · have hs : 0 < β - (γ - κ) - δ := by have hlt := hstrict (Nat.pos_of_ne_zero hk0); omega
      let S := th13Mat p δ kbar (β - (γ - κ) - δ)
      refine ⟨standardCode hκα hκγ hβ 0 0 0 0 S 0,
        standardCode_isType hκα hκγ hβ 0 0 0 0 S 0, ?_⟩
      exact standardCode_rem15_codeKernelDim_eq hp2 hkδ hκα hκγ hβ hs 0 0 S
        (fun j hj ↦ by simp [S, hj]) (fun j _ hj ↦ by simp [S, Nat.not_lt_of_ge hj])

/-- Constructive form of repaired Theorem 13(ii) (`\label{Th:13}`(ii)). -/
theorem IsType.exists_codeKernelDim_eq {p α β γ δ κ kbar : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (htype : SatisfiesTypeCond α β γ δ κ) (hkδ : kbar ≤ δ)
    (hstrict : 1 ≤ kbar → δ + γ < β + κ) :
    ∃ C : ZpZp2AdditiveCode p α β,
      IsType C γ δ κ ∧ codeKernelDim (zpZp2LinearCode C) = γ + 2 * δ - kbar :=
  (IsType.exists_codeKernelDim_eq_iff hp2 htype hkδ).mpr hstrict

/-- **Example** (lines 745–798, bounds): any $\mathbb{Z}_3\mathbb{Z}_9$-additive code of type
$(\alpha, 9; 2, 5; 1)$ has kernel dimension in $\{7, 8, 9, 10, 11, 12\}$. -/
theorem th13_example_bounds {α : ℕ} {C : ZpZp2AdditiveCode 3 α 9} (hC : IsType C 2 5 1) :
    7 ≤ codeKernelDim (zpZp2LinearCode C) ∧ codeKernelDim (zpZp2LinearCode C) ≤ 12 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simpa using hC.codeKernelDim_bounds

/-- **Example** (lines 745–798, `th13Mat` construction): for any $\alpha \ge 1$, any
$T', S'$, and any $0 \le \overline{k} \le 5$, the standard-form code with block `th13Mat 3 5 kbar 3`
has type $(\alpha, 9; 2, 5; 1)$ and kernel dimension $12 - \overline{k}$. -/
theorem th13_example_th13Mat {α kbar : ℕ} (hα : 1 ≤ α) (hkbar : kbar ≤ 5)
    (T' : Matrix (Fin 1) (Fin (α - 1)) (ZMod 3))
    (S' : Matrix (Fin 5) (Fin (α - 1)) (ZMod 3)) :
    IsType (standardCode hα (by decide : 1 ≤ 2) (by decide : 5 + 2 ≤ 9 + 1) T' 0 0 S'
      (th13Mat 3 5 kbar (9 - (2 - 1) - 5)) 0) 2 5 1 ∧
      codeKernelDim (zpZp2LinearCode (standardCode hα (by decide : 1 ≤ 2)
        (by decide : 5 + 2 ≤ 9 + 1) T' 0 0 S' (th13Mat 3 5 kbar (9 - (2 - 1) - 5)) 0)) =
        12 - kbar := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨standardCode_isType _ _ _ _ _ _ _ _ _, ?_⟩
  exact standardCode_rem15_codeKernelDim_eq (p := 3) (by decide) hkbar hα (by decide)
    (by decide) (by decide) T' S' _ (fun j hj ↦ by simp [th13Mat_apply, hj])
    (fun j _ hj ↦ by simp [th13Mat_apply, Nat.not_lt_of_ge hj])

/-- Explicit matrix $S_{12} = 0$ from the $(\alpha, 9; 2, 5; 1)$ example. -/
def th13ExampleS12 : Matrix (Fin 5) (Fin 3) (ZMod 9) := 0

theorem th13ExampleS12_def : th13ExampleS12 = 0 := (rfl)

/-- Explicit matrix $S_{11}$ from the $(\alpha, 9; 2, 5; 1)$ example. -/
def th13ExampleS11 : Matrix (Fin 5) (Fin 3) (ZMod 9) :=
  Matrix.of fun i _ ↦ match i.1 with | 0 => 2 | _ => 0

theorem th13ExampleS11_def :
    th13ExampleS11 = Matrix.of fun i _ ↦ match i.1 with | 0 => 2 | _ => 0 := (rfl)

/-- Explicit matrix $S_{10}$ from the $(\alpha, 9; 2, 5; 1)$ example. -/
def th13ExampleS10 : Matrix (Fin 5) (Fin 3) (ZMod 9) :=
  Matrix.of fun i _ ↦ match i.1 with | 0 | 1 => 2 | _ => 0

theorem th13ExampleS10_def :
    th13ExampleS10 = Matrix.of fun i _ ↦ match i.1 with | 0 | 1 => 2 | _ => 0 := (rfl)

/-- Explicit matrix $S_{9}$ from the $(\alpha, 9; 2, 5; 1)$ example. -/
def th13ExampleS9 : Matrix (Fin 5) (Fin 3) (ZMod 9) :=
  Matrix.of fun i _ ↦ match i.1 with | 0 | 1 | 2 => 2 | _ => 0

theorem th13ExampleS9_def :
    th13ExampleS9 = Matrix.of fun i _ ↦ match i.1 with | 0 | 1 | 2 => 2 | _ => 0 := (rfl)

/-- Explicit matrix $S_{8}$ from the $(\alpha, 9; 2, 5; 1)$ example. -/
def th13ExampleS8 : Matrix (Fin 5) (Fin 3) (ZMod 9) :=
  Matrix.of fun i _ ↦ match i.1 with | 0 | 1 | 2 | 3 => 2 | _ => 0

theorem th13ExampleS8_def :
    th13ExampleS8 = Matrix.of fun i _ ↦ match i.1 with | 0 | 1 | 2 | 3 => 2 | _ => 0 := (rfl)

/-- Explicit matrix $S_{7}$ from the $(\alpha, 9; 2, 5; 1)$ example. -/
def th13ExampleS7 : Matrix (Fin 5) (Fin 3) (ZMod 9) :=
  Matrix.of fun _ _ ↦ 2

theorem th13ExampleS7_def :
    th13ExampleS7 = Matrix.of fun _ _ ↦ 2 := (rfl)

/-- Explicit realization of kernel dimensions $12, 11, 10, 9, 8, 7$ for type $(\alpha, 9; 2, 5; 1)$
over $\mathbb{Z}_3\mathbb{Z}_9$ using $S_{12}, S_{11}, S_{10}, S_9, S_8, S_7$. -/
theorem th13_example_explicit_matrices {α : ℕ} (hα : 1 ≤ α)
    (T' : Matrix (Fin 1) (Fin (α - 1)) (ZMod 3))
    (S' : Matrix (Fin 5) (Fin (α - 1)) (ZMod 3)) :
    let hκγ : 1 ≤ 2 := by decide
    let hβ : 5 + 2 ≤ 9 + 1 := by decide
    codeKernelDim (zpZp2LinearCode (standardCode hα hκγ hβ T' 0 0 S' th13ExampleS12 0)) = 12 ∧
    codeKernelDim (zpZp2LinearCode (standardCode hα hκγ hβ T' 0 0 S' th13ExampleS11 0)) = 11 ∧
    codeKernelDim (zpZp2LinearCode (standardCode hα hκγ hβ T' 0 0 S' th13ExampleS10 0)) = 10 ∧
    codeKernelDim (zpZp2LinearCode (standardCode hα hκγ hβ T' 0 0 S' th13ExampleS9 0)) = 9 ∧
    codeKernelDim (zpZp2LinearCode (standardCode hα hκγ hβ T' 0 0 S' th13ExampleS8 0)) = 8 ∧
    codeKernelDim (zpZp2LinearCode (standardCode hα hκγ hβ T' 0 0 S' th13ExampleS7 0)) = 7 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hmat (k : ℕ) (S : Matrix (Fin 5) (Fin 3) (ZMod 9)) (hk : k ≤ 5)
      (hS : S = th13Mat 3 5 k 3) :
      codeKernelDim (zpZp2LinearCode
        (standardCode hα (by decide : 1 ≤ 2) (by decide : 5 + 2 ≤ 9 + 1) T' 0 0 S' S 0)) =
        12 - k := by
    rw [hS]; exact (th13_example_th13Mat hα hk T' S').2
  refine ⟨hmat 0 _ (by decide) ?_, hmat 1 _ (by decide) ?_, hmat 2 _ (by decide) ?_,
    hmat 3 _ (by decide) ?_, hmat 4 _ (by decide) ?_, hmat 5 _ (by decide) ?_⟩ <;>
    · ext i j; fin_cases i <;> fin_cases j <;> rfl

end TheoremThirteenAndExample

end Papers.arxiv_2205_13981
