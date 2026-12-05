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

public import Papers.arxiv_2201_07113.PreimageSums

/-!
# Evenness Preservation, Sign-Set Symmetry, and Dual-Bent Type Correspondence

This module formalizes the evenness, sign-set symmetry, linear-shift type characterizations, and
dual-type correspondence in Section 2 (`\label{matback}`) of Rumi Melih Pelen, *Three Weight
Ternary Linear Codes from Non-Weakly Regular Bent Functions* (`arXiv:2201.07113v1`):

- Evenness and origin preservation $f^*(x) = f^*(-x)$ and $f^*(0) = f(0)$ for even bent functions.
- Sign-set and preimage-set negation symmetry $B_\pm(f) = -B_\pm(f)$, $C_i(f) = -C_i(f)$, and
  $D_i(f) = -D_i(f)$.
- Weakly regular vs. non-weakly regular sign-set structure and linear-shift type characterizations
  (together with a counterexample when $f$ is not even).
- Type correspondence between an even dual-bent function $f$ and its dual $f^*$ modulo $4$.

## Main declarations

- `paryBentDual_neg_and_zero_of_even`: $f^*(x) = f^*(-x)$ and $f^*(0) = f(0)$ for even bent $f$.
- `neg_posSet_eq_of_even`, `neg_negSet_eq_of_even`, `neg_bentPosPreimage_eq_of_even`,
  `neg_bentNegPreimage_eq_of_even`: negation symmetry of $B_\pm(f)$, $C_i(f)$, and $D_i(f)$.
- `weaklyRegular_posSet_negSet`, `nonWeaklyRegular_posSet_negSet_nonempty`: sign sets of weakly
  regular vs. non-weakly regular bent functions.
- `mem_posSet_iff_sub_bilin_typePlus`, `mem_negSet_iff_sub_bilin_typeMinus`,
  `mem_posSet_iff_add_bilin_typePlus`, `mem_negSet_iff_add_bilin_typeMinus`: linear-shift type
  characterizations.
- `dual_type_of_even`: type correspondence between $f$ and $f^*$ for even dual-bent $f$.

## Source correspondence

- Section 2 (`\label{matback}`): `paryBentDual_neg_and_zero_of_even` (Proposition `\ref{f*0}`),
  `neg_posSet_eq_of_even` & `neg_negSet_eq_of_even` (Observation `\ref{obs}`),
  `weaklyRegular_posSet_negSet` & `nonWeaklyRegular_posSet_negSet_nonempty` (Remark `\ref{rem0}`,
  `\eqref{wrdual}`), `mem_posSet_iff_sub_bilin_typePlus` & `mem_posSet_iff_add_bilin_typePlus`
  (Remark `\ref{type}`), and `dual_type_of_even` (Proposition `\ref{dualtype}`).

## Formalization notes

In Remark `\ref{type}` (`main.tex:269-271`), because the Walsh transform is defined with a minus
sign $\hat{f}(\alpha) = \sum_x \zeta_p^{f(x) - \alpha \cdot x}$, for a general bent function
$f$ the shifted function $x \mapsto f(x) + \alpha \cdot x$ has type $(\pm)$ iff $-\alpha \in
B_\pm(f)$ (equivalently $\alpha \in B_\pm(f)$ iff $x \mapsto f(x) - \alpha \cdot x$ has type
$(\pm)$); under the standing Section 3–4 evenness assumption $f(x) = f(-x)$, $B_\pm(f) =
-B_\pm(f)$ and both forms hold (`mem_posSet_iff_sub_bilin_typePlus`,
`mem_posSet_iff_add_bilin_typePlus`; counterexample for non-even $f$ in
`BoundarySharpness.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2201_07113

open Finset BooleanFunction
open scoped BigOperators NumberField Pointwise

section EvennessAndCosets

variable {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]

private lemma even_card_finset_of_involutive {α : Type*} (σ : α → α)
    (hinv : Function.Involutive σ) (hne : ∀ x : α, σ x ≠ x) :
    ∀ (n : ℕ) (s : Finset α), s.card = n → (∀ x ∈ s, σ x ∈ s) → Even s.card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcard hclosed
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · have hσa : σ a ∈ s := hclosed a ha
      have hne_a : σ a ≠ a := hne a
      let s' := (s.erase a).erase (σ a)
      have hσa_mem_erase : σ a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne_a, hσa⟩
      have hcard' : s'.card + 2 = n := by
        have h1 : s'.card + 1 = (s.erase a).card := Finset.card_erase_add_one hσa_mem_erase
        have h2 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
        omega
      have hclosed' : ∀ x ∈ s', σ x ∈ s' := by
        intro x hx
        have hx1 : x ≠ σ a := (Finset.mem_erase.mp hx).1
        have hx2 : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxs : x ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
        refine Finset.mem_erase.mpr ⟨fun h ↦ hx2 (by rw [← hinv x, h, hinv a]),
          Finset.mem_erase.mpr ⟨fun h ↦ hx1 (by rw [← hinv x, h]), hclosed x hxs⟩⟩
      have hev' := ih s'.card (by omega) s' rfl hclosed'
      rw [hcard, ← hcard']
      exact hev'.add ⟨1, rfl⟩

/-- Parity and zero-value preservation for even bent functions: if $p$ is odd, $f$ is bent,
$f(0) = j$, and $f(x) = f(-x)$ for all $x$, then $f^*(x) = f^*(-x)$ and $f^*(0) = j$. -/
theorem paryBentDual_neg_and_zero_of_even [Fact p.Prime] (hp2 : p ≠ 2)
    [FiniteDimensional (ZMod p) V] {B : LinearMap.BilinForm (ZMod p) V}
    {f : V → ZMod p} (hf : IsPAryBent B f) {j : ZMod p} (hf0 : f 0 = j)
    (heven : ∀ x : V, f x = f (-x)) :
    (∀ x : V, paryBentDual B f x = paryBentDual B f (-x)) ∧ paryBentDual B f 0 = j := by
  classical
  have hwalsh (α : V) : paryWalshTransform B f (-α) = paryWalshTransform B f α := by
    rw [paryWalshTransform_def, paryWalshTransform_def, ← Equiv.sum_comp (Equiv.neg V)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Equiv.neg_apply, ← heven x, map_neg, LinearMap.neg_apply, neg_neg]
  have hdual_even : ∀ α : V, paryBentDual B f α = paryBentDual B f (-α) := by
    intro α
    have heq : paryWalshTransform B f (-α) =
        (if paryBentSign B f α then 1 else -1) *
          kswBaseFactor p (Module.finrank (ZMod p) V) *
          Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
          pRootOfUnityZMod p (paryBentDual B f α) :=
      (hwalsh α).trans (paryWalshTransform_eq_ksw hp2 hf α)
    exact (eq_paryBentSign_and_paryBentDual_of_eq hp2 heq).2.symm
  refine ⟨hdual_even, ?_⟩
  have hodd_card : Odd (Nat.card {x : V // f x = paryBentDual B f 0}) :=
    odd_card_fiber_paryBentDual_zero hp2 hf
  by_contra hne
  have heven_card : Even (Nat.card {x : V // f x = paryBentDual B f 0}) := by
    have hbij : {x : V // f x = paryBentDual B f 0} ≃
        {x : {x : V // x ≠ 0} // f x.1 = paryBentDual B f 0} :=
      { toFun := fun x ↦
          ⟨⟨x.1, fun hx0 ↦ hne (by have h := x.2; rw [hx0, hf0] at h; exact h.symm)⟩, x.2⟩
        invFun := fun x ↦ ⟨x.1.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hp : p.Prime := Fact.out
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h20
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
    let σ : {x : {x : V // x ≠ 0} // f x.1 = paryBentDual B f 0} →
        {x : {x : V // x ≠ 0} // f x.1 = paryBentDual B f 0} :=
      fun x ↦ ⟨⟨-x.1.1, neg_ne_zero.mpr x.1.2⟩, (heven x.1.1).symm.trans x.2⟩
    have hinv : Function.Involutive σ := fun x ↦ by ext; simp [σ]
    have hnofix : ∀ x, σ x ≠ x := by
      intro x hfix
      have hneg : -x.1.1 = x.1.1 := congrArg (fun y ↦ y.1.1) hfix
      have h2x : (2 : ZMod p) • x.1.1 = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp hneg.symm
      have hx0 : x.1.1 = 0 := by
        calc x.1.1
          _ = ((2 : ZMod p)⁻¹ * 2) • x.1.1 := by rw [inv_mul_cancel₀ h2ne, one_smul]
          _ = (2 : ZMod p)⁻¹ • ((2 : ZMod p) • x.1.1) := mul_smul _ _ _
          _ = 0 := by rw [h2x, smul_zero]
      exact x.1.2 hx0
    exact even_card_finset_of_involutive σ hinv hnofix _ Finset.univ rfl
      (fun _ _ ↦ Finset.mem_univ _)
  exact (Nat.not_even_iff_odd.mpr hodd_card) heven_card

/-- Sign-set symmetry for even bent functions: if $f(x) = f(-x)$ for all $x$, then
$-B_+(f) = B_+(f)$. -/
theorem neg_posSet_eq_of_even [Fact p.Prime] (hp2 : p ≠ 2)
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} (hf : IsPAryBent B f)
    (heven : ∀ x : V, f x = f (-x)) :
    -paryBentPosSet B f = paryBentPosSet B f := by
  have hwalsh (α : V) : paryWalshTransform B f (-α) = paryWalshTransform B f α := by
    rw [paryWalshTransform_def, paryWalshTransform_def, ← Equiv.sum_comp (Equiv.neg V)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Equiv.neg_apply, ← heven x, map_neg, LinearMap.neg_apply, neg_neg]
  have hsign (α : V) : paryBentSign B f (-α) = paryBentSign B f α := by
    have heq : paryWalshTransform B f (-α) =
        (if paryBentSign B f α then 1 else -1) *
          kswBaseFactor p (Module.finrank (ZMod p) V) *
          Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
          pRootOfUnityZMod p (paryBentDual B f α) :=
      (hwalsh α).trans (paryWalshTransform_eq_ksw hp2 hf α)
    exact (eq_paryBentSign_and_paryBentDual_of_eq hp2 heq).1
  ext α
  simp only [Set.mem_neg, mem_paryBentPosSet_iff]
  exact ⟨fun h ↦ by simpa [hsign] using h, fun h ↦ by rwa [hsign]⟩

/-- Negative sign-set symmetry for even bent functions. -/
theorem neg_negSet_eq_of_even [Fact p.Prime] (hp2 : p ≠ 2)
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} (hf : IsPAryBent B f)
    (heven : ∀ x : V, f x = f (-x)) :
    -paryBentNegSet B f = paryBentNegSet B f := by
  have hpos := neg_posSet_eq_of_even hp2 hf heven
  ext α
  simp only [Set.mem_neg, mem_paryBentNegSet_iff]
  have hiff : (-α ∈ paryBentPosSet B f) ↔ (α ∈ paryBentPosSet B f) := by
    rw [← Set.mem_neg, hpos]
  simp only [mem_paryBentPosSet_iff] at hiff
  cases h1 : paryBentSign B f (-α) <;> cases h2 : paryBentSign B f α <;> simp_all

/-- Symmetry of $C_i(f)$ under negation when $f$ is even. -/
lemma neg_bentPosPreimage_eq_of_even [Fact p.Prime] (hp2 : p ≠ 2)
    [FiniteDimensional (ZMod p) V] {B : LinearMap.BilinForm (ZMod p) V}
    {f : V → ZMod p} (hf : IsPAryBent B f) (heven : ∀ x : V, f x = f (-x)) (i : ZMod p) :
    -bentPosPreimage B f i = bentPosPreimage B f i := by
  have hpos := neg_posSet_eq_of_even hp2 hf heven
  have hdual := (paryBentDual_neg_and_zero_of_even hp2 hf rfl heven).1
  ext α
  simp only [Set.mem_neg, mem_bentPosPreimage_iff]
  have hmem : -α ∈ paryBentPosSet B f ↔ α ∈ paryBentPosSet B f := by
    rw [← Set.mem_neg, hpos]
  rw [hmem, ← hdual α]

/-- Symmetry of $D_i(f)$ under negation when $f$ is even. -/
lemma neg_bentNegPreimage_eq_of_even [Fact p.Prime] (hp2 : p ≠ 2)
    [FiniteDimensional (ZMod p) V] {B : LinearMap.BilinForm (ZMod p) V}
    {f : V → ZMod p} (hf : IsPAryBent B f) (heven : ∀ x : V, f x = f (-x)) (i : ZMod p) :
    -bentNegPreimage B f i = bentNegPreimage B f i := by
  have hneg := neg_negSet_eq_of_even hp2 hf heven
  have hdual := (paryBentDual_neg_and_zero_of_even hp2 hf rfl heven).1
  ext α
  simp only [Set.mem_neg, mem_bentNegPreimage_iff]
  have hmem : -α ∈ paryBentNegSet B f ↔ α ∈ paryBentNegSet B f := by
    rw [← Set.mem_neg, hneg]
  rw [hmem, ← hdual α]

/-- Weakly regular sign-set structure: if $f$ is weakly regular of type $(+)$
(resp. $(-)$), then $B_+(f) = \top$ and $B_-(f) = \emptyset$ (resp. $B_-(f) = \top$ and
$B_+(f) = \emptyset$). -/
theorem weaklyRegular_posSet_negSet {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p}
    (hwr : IsWeaklyRegularBent B f) :
    (IsBentTypePlus B f → paryBentPosSet B f = Set.univ ∧ paryBentNegSet B f = ∅) ∧
      (IsBentTypeMinus B f → paryBentNegSet B f = Set.univ ∧ paryBentPosSet B f = ∅) := by
  obtain ⟨hf, s, hs⟩ := hwr
  refine ⟨fun hplus ↦ ?_, fun hminus ↦ ?_⟩
  · have hs_true : s = true := (hs 0).symm.trans hplus.2
    refine ⟨Set.eq_univ_iff_forall.mpr fun α ↦ (hs α).trans hs_true,
      Set.eq_empty_iff_forall_notMem.mpr fun α hα ↦ ?_⟩
    exact Bool.noConfusion ((hs α).symm.trans hα |>.symm.trans hs_true)
  · have hs_false : s = false := (hs 0).symm.trans hminus.2
    refine ⟨Set.eq_univ_iff_forall.mpr fun α ↦ (hs α).trans hs_false,
      Set.eq_empty_iff_forall_notMem.mpr fun α hα ↦ ?_⟩
    exact Bool.noConfusion ((hs α).symm.trans hα |>.symm.trans hs_false)

/-- Non-weakly regular bent functions have nonempty $B_+(f)$ and $B_-(f)$. -/
theorem nonWeaklyRegular_posSet_negSet_nonempty {B : LinearMap.BilinForm (ZMod p) V}
    {f : V → ZMod p} (hnwr : IsNonWeaklyRegularBent B f) :
    (paryBentPosSet B f).Nonempty ∧ (paryBentNegSet B f).Nonempty :=
  (isNonWeaklyRegularBent_iff_nonempty_pos_neg.mp hnwr).2

/-- Dual Walsh transform and type correspondence for weakly regular bent functions: if $f$ is
weakly regular with constant sign $\epsilon \in \{+1, -1\}$, then
$\widehat{f^*}(\alpha) = \epsilon \cdot \varepsilon_{p, n}^{-1} p^{n/2} \zeta_p^{f(-\alpha)}$, and
the types of $f$ and $f^*$ agree for $p^n \equiv 1 \pmod 4$ and differ for
$p^n \equiv 3 \pmod 4$. -/
theorem weaklyRegular_dual_walsh_and_type [Fact p.Prime] (hp2 : p ≠ 2)
    [FiniteDimensional (ZMod p) V] {B : LinearMap.BilinForm (ZMod p) V}
    (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate) {f : V → ZMod p}
    (hwr : IsWeaklyRegularBent B f) :
    (∀ α : V,
      paryWalshTransform B (paryBentDual B f) α =
        (if paryBentSign B f 0 then 1 else -1) *
          (kswBaseFactor p (Module.finrank (ZMod p) V))⁻¹ *
          Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
          pRootOfUnityZMod p (f (-α))) ∧
    (p ^ Module.finrank (ZMod p) V % 4 = 1 →
      (IsBentTypePlus B (paryBentDual B f) ↔ IsBentTypePlus B f)) ∧
    (p ^ Module.finrank (ZMod p) V % 4 ≠ 1 →
      (IsBentTypePlus B (paryBentDual B f) ↔ IsBentTypeMinus B f)) := by
  have hp : p.Prime := Fact.out
  let n := Module.finrank (ZMod p) V
  have ⟨hf, s, hs⟩ := hwr
  have hs0 : s = paryBentSign B f 0 := (hs 0).symm
  have hwalsh_dual (α : V) :
      paryWalshTransform B (paryBentDual B f) α =
        (if s then 1 else -1) * (kswBaseFactor p n)⁻¹ *
          Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
          pRootOfUnityZMod p (f (-α)) := by
    have hinv := sum_pRootOfUnityZMod_mul_paryWalshTransform hB_symm hB_nd f (-α)
    have hsum_f :
        (∑ x : V, pRootOfUnityZMod p (B x (-α)) * paryWalshTransform B f x) =
          (if s then 1 else -1) * kswBaseFactor p n *
            Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
            paryWalshTransform B (paryBentDual B f) α := by
      rw [paryWalshTransform_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [paryWalshTransform_eq_ksw hp2 hf x, hs x, map_neg, hB_symm.eq x α]
      have hmul :
          pRootOfUnityZMod p (-B α x) *
              ((if s then 1 else -1) * kswBaseFactor p n *
                Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
                pRootOfUnityZMod p (paryBentDual B f x)) =
            (if s then 1 else -1) * kswBaseFactor p n *
              Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
              (pRootOfUnityZMod p (paryBentDual B f x) * pRootOfUnityZMod p (-B α x)) := by ring
      rw [hmul, ← pRootOfUnityZMod_add, ← sub_eq_add_neg]
    have hcard : (Fintype.card V : ℂ) =
        Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
          Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) := by
      rw [card_eq_pow_finrank (p := p), ← Complex.ofReal_mul,
        ← Real.rpow_add (Nat.cast_pos.mpr hp.pos), add_halves, Real.rpow_natCast]
      norm_cast
    have hrpow_ne : Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _).ne'
    have hs_ne : (if s then (1 : ℂ) else -1) ≠ 0 := by cases s <;> norm_num
    have hkb_ne : kswBaseFactor p n ≠ 0 := by
      rw [kswBaseFactor_def]; split_ifs <;> simp [Complex.I_ne_zero]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hs_ne hkb_ne) hrpow_ne)
    rw [← hsum_f, hinv]
    have hsq : (if s then (1 : ℂ) else -1) * (if s then (1 : ℂ) else -1) = 1 := by
      cases s <;> norm_num
    have hkb_inv : kswBaseFactor p n * (kswBaseFactor p n)⁻¹ = 1 := mul_inv_cancel₀ hkb_ne
    calc (Fintype.card V : ℂ) * pRootOfUnityZMod p (f (-α))
      _ = Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
            Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * pRootOfUnityZMod p (f (-α)) := by
          rw [hcard]
      _ = ((if s then 1 else -1) * (if s then 1 else -1)) *
            (kswBaseFactor p n * (kswBaseFactor p n)⁻¹) *
            (Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) *
              Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2))) *
            pRootOfUnityZMod p (f (-α)) := by rw [hsq, hkb_inv]; ring
      _ = _ := by ring
  have hd_wr := hwr.dual hp2 hB_symm hB_nd
  refine ⟨fun α ↦ hs0 ▸ hwalsh_dual α, fun hmod ↦ ?_, fun hmod ↦ ?_⟩
  · change p ^ n % 4 = 1 at hmod
    have hkb1 : kswBaseFactor p n = 1 := by simp [kswBaseFactor_def, hmod]
    have hw0 : paryWalshTransform B (paryBentDual B f) 0 =
        (if s then 1 else -1) * kswBaseFactor p n *
          Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * pRootOfUnityZMod p (f 0) := by
      simpa [hkb1] using hwalsh_dual 0
    have hs_dual := (eq_paryBentSign_and_paryBentDual_of_eq hp2 hw0).1
    rw [isBentTypePlus_iff, isBentTypePlus_iff, hs_dual, hs0]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨hf, h⟩, fun ⟨_, h⟩ ↦ ⟨hd_wr.1, h⟩⟩
  · change p ^ n % 4 ≠ 1 at hmod
    have hkbI : kswBaseFactor p n = Complex.I := by simp [kswBaseFactor_def, hmod]
    have hinvI : (Complex.I)⁻¹ = -Complex.I := by simp
    have hneg_ite : -(if s then (1 : ℂ) else -1) = (if !s then 1 else -1) := by
      cases s <;> simp
    have hw0 : paryWalshTransform B (paryBentDual B f) 0 =
        (if !s then 1 else -1) * kswBaseFactor p n *
          Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * pRootOfUnityZMod p (f 0) := by
      have h0 := hwalsh_dual 0
      rw [neg_zero, hkbI, hinvI] at h0
      calc paryWalshTransform B (paryBentDual B f) 0
        _ = (-(if s then 1 else -1)) * Complex.I *
              Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) * pRootOfUnityZMod p (f 0) := by
            rw [h0]; ring
        _ = _ := by rw [hneg_ite, hkbI]
    have hs_dual := (eq_paryBentSign_and_paryBentDual_of_eq hp2 hw0).1
    rw [isBentTypePlus_iff, isBentTypeMinus_iff, hs_dual, hs0]
    cases paryBentSign B f 0
    · exact ⟨fun _ ↦ ⟨hf, rfl⟩, fun _ ↦ ⟨hd_wr.1, rfl⟩⟩
    · exact ⟨fun ⟨_, h⟩ ↦ Bool.noConfusion h, fun ⟨_, h⟩ ↦ Bool.noConfusion h⟩

/-- Linear-shift type characterization for $B_+(f)$: $\alpha \in B_+(f)$ if and only if
$x \mapsto f(x) - B(\alpha, x)$ is of type $(+)$. -/
theorem mem_posSet_iff_sub_bilin_typePlus [Fact p.Prime] (hp2 : p ≠ 2)
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} (hf : IsPAryBent B f) (α : V) :
    α ∈ paryBentPosSet B f ↔ IsBentTypePlus B (fun x ↦ f x - B α x) := by
  have hwalsh : paryWalshTransform B (fun x ↦ f x - B α x) 0 = paryWalshTransform B f α := by
    rw [paryWalshTransform_def, paryWalshTransform_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [sub_eq_add_neg]
  have hbent : IsPAryBent B (fun x ↦ f x - B α x) := by
    intro β
    have hshift : paryWalshTransform B (fun x ↦ f x - B α x) β =
        paryWalshTransform B f (α + β) := by
      rw [paryWalshTransform_def, paryWalshTransform_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [map_add, LinearMap.add_apply, sub_eq_add_neg, add_assoc, mul_comm]
    rw [hshift]
    exact hf (α + β)
  rw [mem_paryBentPosSet_iff_walsh hp2 hf α, isBentTypePlus_iff_walsh hp2]
  refine ⟨fun hw ↦ ⟨hbent, ?_⟩, fun ⟨_, hw⟩ ↦ ?_⟩
  · have heq : paryWalshTransform B (fun x ↦ f x - B α x) 0 =
        (if true then 1 else -1) * kswBaseFactor p (Module.finrank (ZMod p) V) *
          Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
          pRootOfUnityZMod p (paryBentDual B f α) := by
      simpa using hwalsh.trans hw
    have hd := (eq_paryBentSign_and_paryBentDual_of_eq hp2 heq).2
    simpa [hd] using hwalsh.trans hw
  · have heq : paryWalshTransform B f α =
        (if true then 1 else -1) * kswBaseFactor p (Module.finrank (ZMod p) V) *
          Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
          pRootOfUnityZMod p (paryBentDual B (fun x ↦ f x - B α x) 0) := by
      simpa using hwalsh.symm.trans hw
    have hd := (eq_paryBentSign_and_paryBentDual_of_eq hp2 heq).2
    simpa [hd] using hwalsh.symm.trans hw

/-- Linear-shift type characterization for $B_-(f)$: $\alpha \in B_-(f)$ if and only if
$x \mapsto f(x) - B(\alpha, x)$ is of type $(-)$. -/
theorem mem_negSet_iff_sub_bilin_typeMinus [Fact p.Prime] (hp2 : p ≠ 2)
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} (hf : IsPAryBent B f) (α : V) :
    α ∈ paryBentNegSet B f ↔ IsBentTypeMinus B (fun x ↦ f x - B α x) := by
  have hbent : IsPAryBent B (fun x ↦ f x - B α x) := by
    intro β
    have hshift : paryWalshTransform B (fun x ↦ f x - B α x) β =
        paryWalshTransform B f (α + β) := by
      rw [paryWalshTransform_def, paryWalshTransform_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [map_add, LinearMap.add_apply, sub_eq_add_neg, add_assoc, mul_comm]
    rw [hshift]
    exact hf (α + β)
  have hpos := mem_posSet_iff_sub_bilin_typePlus hp2 hf α
  rw [mem_paryBentNegSet_iff, isBentTypeMinus_iff]
  rw [mem_paryBentPosSet_iff, isBentTypePlus_iff] at hpos
  cases h1 : paryBentSign B f α <;> cases h2 : paryBentSign B (fun x ↦ f x - B α x) 0 <;>
    simp_all

/-- Even-function variant of `mem_posSet_iff_sub_bilin_typePlus`: for even $f$,
$\alpha \in B_+(f)$ iff $x \mapsto f(x) + B(\alpha, x)$ is of type $(+)$. -/
theorem mem_posSet_iff_add_bilin_typePlus [Fact p.Prime] (hp2 : p ≠ 2)
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} (hf : IsPAryBent B f)
    (heven : ∀ x : V, f x = f (-x)) (α : V) :
    α ∈ paryBentPosSet B f ↔ IsBentTypePlus B (fun x ↦ f x + B α x) := by
  have hneg : -α ∈ paryBentPosSet B f ↔ α ∈ paryBentPosSet B f := by
    rw [← Set.mem_neg, neg_posSet_eq_of_even hp2 hf heven]
  rw [← hneg, mem_posSet_iff_sub_bilin_typePlus hp2 hf (-α)]
  simp [map_neg, LinearMap.neg_apply, sub_neg_eq_add]

/-- Even-function variant of `mem_negSet_iff_sub_bilin_typeMinus`: for even $f$,
$\alpha \in B_-(f)$ iff $x \mapsto f(x) + B(\alpha, x)$ is of type $(-)$. -/
theorem mem_negSet_iff_add_bilin_typeMinus [Fact p.Prime] (hp2 : p ≠ 2)
    {B : LinearMap.BilinForm (ZMod p) V} {f : V → ZMod p} (hf : IsPAryBent B f)
    (heven : ∀ x : V, f x = f (-x)) (α : V) :
    α ∈ paryBentNegSet B f ↔ IsBentTypeMinus B (fun x ↦ f x + B α x) := by
  have hneg : -α ∈ paryBentNegSet B f ↔ α ∈ paryBentNegSet B f := by
    rw [← Set.mem_neg, neg_negSet_eq_of_even hp2 hf heven]
  rw [← hneg, mem_negSet_iff_sub_bilin_typeMinus hp2 hf (-α)]
  simp [map_neg, LinearMap.neg_apply, sub_neg_eq_add]

private lemma even_card_symmetric_set_of_zero_notMem [Fact p.Prime] (hp2 : p ≠ 2)
    {S : Set V} [DecidablePred (· ∈ S)] (hsym : ∀ x ∈ S, -x ∈ S) (h0 : (0 : V) ∉ S) :
    Even S.toFinset.card := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h20
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have hbij : S.toFinset.card = (Finset.univ : Finset {x : V // x ∈ S.toFinset}).card := by
    rw [Finset.card_univ, Fintype.card_coe]
  rw [hbij]
  let σ : {x : V // x ∈ S.toFinset} → {x : V // x ∈ S.toFinset} :=
    fun x ↦ ⟨-x.1, Set.mem_toFinset.mpr (hsym x.1 (Set.mem_toFinset.mp x.2))⟩
  have hinv : Function.Involutive σ := fun x ↦ by ext; simp [σ]
  have hnofix : ∀ x : {x : V // x ∈ S.toFinset}, σ x ≠ x := by
    intro x hfix
    have hneg : -x.1 = x.1 := congrArg Subtype.val hfix
    have h2x : (2 : ZMod p) • x.1 = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hneg.symm
    have hx0 : x.1 = 0 := by
      calc x.1
        _ = ((2 : ZMod p)⁻¹ * 2) • x.1 := by rw [inv_mul_cancel₀ h2ne, one_smul]
        _ = (2 : ZMod p)⁻¹ • ((2 : ZMod p) • x.1) := mul_smul _ _ _
        _ = 0 := by rw [h2x, smul_zero]
    exact h0 (hx0 ▸ Set.mem_toFinset.mp x.2)
  exact even_card_finset_of_involutive σ hinv hnofix _ Finset.univ rfl
    (fun _ _ ↦ Finset.mem_univ _)

private lemma even_card_contradiction_of_sum_eq [Fact p.Prime] (hp2 : p ≠ 2)
    {S : Set V}
    (hsym : ∀ x ∈ S, -x ∈ S) (h0_not : (0 : V) ∉ S)
    (P : ZMod p → Set V) [∀ j, DecidablePred (· ∈ P j)]
    (hP_part : ∀ x, x ∈ S ↔ ∃ j : ZMod p, x ∈ P j)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_sym : ∀ j x, x ∈ P j → -x ∈ P j)
    (sgn : Bool) {j₀ : ZMod p}
    (hsum : ∑ j : ZMod p, ((P j).toFinset.card : ℂ) * pRootOfUnityZMod p j =
      (if sgn then 1 else -1) * (kswBaseFactor p (Module.finrank (ZMod p) V))⁻¹ *
        Complex.ofReal ((p : ℝ) ^ ((Module.finrank (ZMod p) V : ℝ) / 2)) *
        pRootOfUnityZMod p j₀) :
    False := by
  classical
  have hp : p.Prime := Fact.out
  have hodd_p : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  let n := Module.finrank (ZMod p) V
  have hS_even : Even S.toFinset.card := even_card_symmetric_set_of_zero_notMem hp2 hsym h0_not
  have hS_sum : ∑ j : ZMod p, (P j).toFinset.card = S.toFinset.card := by
    have hunion : S.toFinset = Finset.univ.biUnion (fun j : ZMod p ↦ (P j).toFinset) := by
      ext x; simp [hP_part]
    have hd : Set.PairwiseDisjoint (Finset.univ : Finset (ZMod p))
        (fun j : ZMod p ↦ (P j).toFinset) := by
      intro i _ j _ hij; exact Set.disjoint_toFinset.mpr (hP_disj i j hij)
    rw [hunion, Finset.card_biUnion hd]
  have hP_even : ∀ j : ZMod p, Even (P j).toFinset.card := by
    intro j
    refine even_card_symmetric_set_of_zero_notMem hp2 (hP_sym j) ?_
    intro h0j
    exact h0_not ((hP_part 0).mpr ⟨j, h0j⟩)
  by_cases hn_even : Even n
  · obtain ⟨m, hm⟩ := hn_even
    have hmod : p ^ n % 4 = 1 := by
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      have hsq : p ^ 2 % 4 = 1 := by
        rcases hp4 with h1 | h1 <;> rw [sq, Nat.mul_mod, h1]
      rw [hm, ← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow, Nat.one_mod]
    have hbase : kswBaseFactor p n = 1 := by simp [kswBaseFactor_def, hmod]
    have hrpow : Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) = ((p ^ m : ℕ) : ℂ) := by
      have hn_eq : (n : ℝ) / 2 = (m : ℝ) := by
        have : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : n = 2 * m)
        linarith
      rw [hn_eq, Real.rpow_natCast]
      norm_cast
    rw [hbase, inv_one, hrpow] at hsum
    let sZ : ℤ := if sgn then 1 else -1
    let b : ZMod p → ℤ := fun j ↦ if j = j₀ then sZ * ((p ^ m : ℕ) : ℤ) else 0
    have hb_sum : ∑ j : ZMod p, (b j : ℂ) * pRootOfUnityZMod p j =
        (if sgn then 1 else -1) * 1 * ((p ^ m : ℕ) : ℂ) * pRootOfUnityZMod p j₀ := by
      rw [Finset.sum_eq_single j₀]
      · simp only [b, ↓reduceIte, sZ]
        cases sgn <;> simp
      · intro j _ hj; simp [b, hj]
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    have hdiff := sub_eq_sub_zero_of_sum_int_mul_pRootOfUnityZMod_eq
      (fun j ↦ ((P j).toFinset.card : ℤ)) b (hsum.trans hb_sum.symm)
    let k : ℤ := ((P 0).toFinset.card : ℤ) - b 0
    have hsum_Z : (S.toFinset.card : ℤ) - sZ * (p ^ m : ℕ) = (p : ℤ) * k := by
      have h1 : ∑ j : ZMod p, (((P j).toFinset.card : ℤ) - b j) = ∑ _j : ZMod p, k :=
        Finset.sum_congr rfl fun j _ ↦ hdiff j
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul] at h1
      have hP_Z : ∑ j : ZMod p, ((P j).toFinset.card : ℤ) = (S.toFinset.card : ℤ) := by
        exact_mod_cast hS_sum
      have hb_Z : ∑ j : ZMod p, b j = sZ * ((p ^ m : ℕ) : ℤ) := by
        rw [Finset.sum_eq_single j₀]
        · simp [b]
        · intro j _ hj; simp [b, hj]
        · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
      rw [hP_Z, hb_Z] at h1
      exact h1
    have hnot_zero : (1 : ZMod p) ≠ 0 := by
      have : NeZero p := ⟨hp.ne_zero⟩
      exact one_ne_zero
    have hk_eq : ((P (j₀ + 1)).toFinset.card : ℤ) = k := by
      have h := hdiff (j₀ + 1)
      have hne : j₀ + 1 ≠ j₀ := add_ne_left.mpr hnot_zero
      simpa [b, hne, k] using h
    have hk_even : Even k := by
      rw [← hk_eq]
      obtain ⟨r, hr⟩ := hP_even (j₀ + 1)
      exact ⟨r, by exact_mod_cast hr⟩
    have hpm_odd : Odd ((p ^ m : ℕ) : ℤ) := by
      obtain ⟨r, hr⟩ := (Nat.odd_iff.mpr hodd_p).pow
      exact ⟨r, by exact_mod_cast hr⟩
    have hS_even_Z : Even (S.toFinset.card : ℤ) := by
      obtain ⟨r, hr⟩ := hS_even
      exact ⟨r, by exact_mod_cast hr⟩
    have hsZ_pm_odd : Odd (sZ * ((p ^ m : ℕ) : ℤ)) := by
      dsimp [sZ]
      cases sgn
      · simpa using hpm_odd.neg
      · simpa using hpm_odd
    have hodd_lhs : Odd ((S.toFinset.card : ℤ) - sZ * ((p ^ m : ℕ) : ℤ)) :=
      hS_even_Z.sub_odd hsZ_pm_odd
    obtain ⟨t, ht⟩ := hk_even
    have hev_lhs : Even ((p : ℤ) * k) := ⟨p * t, by rw [ht]; ring⟩
    rw [hsum_Z] at hodd_lhs
    exact (Int.not_even_iff_odd.mpr hodd_lhs) hev_lhs
  · have hn_odd : Odd n := Nat.not_even_iff_odd.mp hn_even
    obtain ⟨m, hm⟩ := hn_odd
    have hgauss := sum_legendreSym_mul_pRootOfUnityZMod (p := p) hp2
    have hbase_inv : (kswBaseFactor p n)⁻¹ *
        Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) =
        (if p % 4 = 1 then (1 : ℂ) else -1) * ((p ^ m : ℕ) : ℂ) *
          (∑ d : ZMod p, (legendreSym p d.val : ℂ) * pRootOfUnityZMod p d) := by
      have hn_rpow : Complex.ofReal ((p : ℝ) ^ ((n : ℝ) / 2)) =
          ((p ^ m : ℕ) : ℂ) * Complex.ofReal (Real.sqrt p) := by
        have hn_eq : (n : ℝ) / 2 = (m : ℝ) + 1 / 2 := by
          have : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast (by omega : n = 2 * m + 1)
          linarith
        rw [hn_eq, Real.rpow_add (Nat.cast_pos.mpr hp.pos), Real.rpow_natCast,
          ← Real.sqrt_eq_rpow, Complex.ofReal_mul]
        norm_cast
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      have hsq : p ^ 2 % 4 = 1 := by
        rcases hp4 with h1 | h1 <;> rw [sq, Nat.mul_mod, h1]
      have hpow_mod : p ^ n % 4 = p % 4 := by
        rw [hm, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, Nat.one_mod, one_mul,
          pow_one, Nat.mod_mod]
      rcases hp4 with h1 | h3
      · have hmod : p ^ n % 4 = 1 := by rw [hpow_mod, h1]
        have hkb : kswBaseFactor p n = 1 := by simp [kswBaseFactor_def, hmod]
        simp only [h1, ↓reduceIte] at hgauss ⊢
        rw [hkb, inv_one, one_mul, hn_rpow, hgauss]
        ring
      · have hmod : ¬ (p ^ n % 4 = 1) := by rw [hpow_mod, h3]; omega
        have hkb : kswBaseFactor p n = Complex.I := by simp [kswBaseFactor_def, hmod]
        have hinvI : (Complex.I)⁻¹ = -Complex.I := by simp
        simp only [h3, Nat.reduceEqDiff, ↓reduceIte] at hgauss ⊢
        rw [hkb, hinvI, hn_rpow, hgauss]
        ring
    dsimp only [n] at hbase_inv
    rw [mul_assoc (if sgn then (1 : ℂ) else -1), hbase_inv] at hsum
    let eps : ℤ := (if sgn then 1 else -1) * (if p % 4 = 1 then 1 else -1)
    let b : ZMod p → ℤ := fun j ↦ eps * ((p ^ m : ℕ) : ℤ) * legendreSym p (j - j₀).val
    have hb_sum : ∑ j : ZMod p, (b j : ℂ) * pRootOfUnityZMod p j =
        (if sgn then 1 else -1) *
          ((if p % 4 = 1 then (1 : ℂ) else -1) * ((p ^ m : ℕ) : ℂ) *
            (∑ d : ZMod p, (legendreSym p d.val : ℂ) * pRootOfUnityZMod p d)) *
          pRootOfUnityZMod p j₀ := by
      have hepsC : (eps : ℂ) =
          (if sgn then (1 : ℂ) else -1) * (if p % 4 = 1 then (1 : ℂ) else -1) := by
        dsimp [eps]
        cases sgn <;> split_ifs <;> simp
      have hrhs : (if sgn then (1 : ℂ) else -1) *
          ((if p % 4 = 1 then (1 : ℂ) else -1) * ((p ^ m : ℕ) : ℂ) *
            (∑ d : ZMod p, (legendreSym p d.val : ℂ) * pRootOfUnityZMod p d)) *
          pRootOfUnityZMod p j₀ =
          ∑ d : ZMod p, (eps : ℂ) * ((p ^ m : ℕ) : ℂ) * (legendreSym p d.val : ℂ) *
            (pRootOfUnityZMod p d * pRootOfUnityZMod p j₀) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [hepsC]
        ring
      rw [hrhs]
      refine Finset.sum_bij (fun j _ ↦ j - j₀) (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ heq ↦ sub_left_injective heq)
        (fun d _ ↦ ⟨d + j₀, Finset.mem_univ _, add_sub_cancel_right d j₀⟩) (fun j _ ↦ ?_)
      simp only [b, Int.cast_mul, Int.cast_natCast]
      rw [← pRootOfUnityZMod_add, sub_add_cancel]
    have hdiff := sub_eq_sub_zero_of_sum_int_mul_pRootOfUnityZMod_eq
      (fun j ↦ ((P j).toFinset.card : ℤ)) b (hsum.trans hb_sum.symm)
    let k : ℤ := ((P 0).toFinset.card : ℤ) - b 0
    have h0_eq : ((P j₀).toFinset.card : ℤ) = k := by
      have h := hdiff j₀
      simpa [b, k] using h
    have h1_eq : ((P (j₀ + 1)).toFinset.card : ℤ) - eps * ((p ^ m : ℕ) : ℤ) = k := by
      have : Fact (1 < p) := ⟨hp.one_lt⟩
      have h := hdiff (j₀ + 1)
      have hval1 : ((1 : ZMod p).val : ℤ) = 1 := by
        rw [ZMod.val_one, Nat.cast_one]
      have hleg1 : legendreSym p (1 : ZMod p).val = 1 := by
        rw [hval1]
        exact legendreSym.at_one p
      dsimp only [b, k] at h
      rw [add_sub_cancel_left, hleg1, mul_one] at h
      exact h
    have hk_even : Even k := by
      rw [← h0_eq]
      obtain ⟨r, hr⟩ := hP_even j₀
      exact ⟨r, by exact_mod_cast hr⟩
    have h1_even : Even ((P (j₀ + 1)).toFinset.card : ℤ) := by
      obtain ⟨r, hr⟩ := hP_even (j₀ + 1)
      exact ⟨r, by exact_mod_cast hr⟩
    have hpm_odd : Odd ((p ^ m : ℕ) : ℤ) := by
      obtain ⟨r, hr⟩ := (Nat.odd_iff.mpr hodd_p).pow
      exact ⟨r, by exact_mod_cast hr⟩
    have heps_pm_odd : Odd (eps * ((p ^ m : ℕ) : ℤ)) := by
      dsimp [eps]
      cases sgn <;> split_ifs <;> simpa using hpm_odd
    have hodd_sub : Odd (((P (j₀ + 1)).toFinset.card : ℤ) - eps * ((p ^ m : ℕ) : ℤ)) :=
      h1_even.sub_odd heps_pm_odd
    rw [h1_eq] at hodd_sub
    exact (Int.not_even_iff_odd.mpr hodd_sub) hk_even

/-- Type relation between an even dual-bent function $f$ and its dual $f^*$:
for $p^n \equiv 1 \pmod 4$, $f^*$ has the same type as $f$; for $p^n \equiv 3 \pmod 4$, $f^*$ has
the opposite type from $f$. -/
theorem dual_type_of_even [Fact p.Prime] (hp2 : p ≠ 2) [FiniteDimensional (ZMod p) V]
    {B : LinearMap.BilinForm (ZMod p) V} (hB_symm : B.IsSymm) (hB_nd : B.Nondegenerate)
    {f : V → ZMod p} (hf : IsPAryDualBent B f) (heven : ∀ x : V, f x = f (-x)) :
    (p ^ Module.finrank (ZMod p) V % 4 = 1 →
      (IsBentTypePlus B (paryBentDual B f) ↔ IsBentTypePlus B f)) ∧
    (p ^ Module.finrank (ZMod p) V % 4 ≠ 1 →
      (IsBentTypePlus B (paryBentDual B f) ↔ IsBentTypeMinus B f)) := by
  have hpos_sym : ∀ α ∈ paryBentPosSet B f, -α ∈ paryBentPosSet B f := by
    intro α hα
    rwa [← Set.mem_neg, neg_posSet_eq_of_even hp2 hf.1 heven]
  have hneg_sym : ∀ α ∈ paryBentNegSet B f, -α ∈ paryBentNegSet B f := by
    intro α hα
    rwa [← Set.mem_neg, neg_negSet_eq_of_even hp2 hf.1 heven]
  have hS0 := bentPosCharSum_eq hp2 hB_symm hB_nd hf 0
  have hS1 := bentNegCharSum_eq hp2 hB_symm hB_nd hf 0
  have hfun0 : (fun α ↦ paryBentDual B f α + B α 0) = paryBentDual B f := by
    ext α; simp
  rw [hfun0] at hS0 hS1
  have hS0_decomp := bentPosCharSum_eq_sum_bentPosPreimage B f 0
  have hS1_decomp := bentNegCharSum_eq_sum_bentNegPreimage B f 0
  simp only [map_zero, pRootOfUnityZMod_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    at hS0_decomp hS1_decomp
  have hC_sym : ∀ j x, x ∈ bentPosPreimage B f j → -x ∈ bentPosPreimage B f j := by
    intro j x hx
    rwa [← Set.mem_neg, neg_bentPosPreimage_eq_of_even hp2 hf.1 heven j]
  have hD_sym : ∀ j x, x ∈ bentNegPreimage B f j → -x ∈ bentNegPreimage B f j := by
    intro j x hx
    rwa [← Set.mem_neg, neg_bentNegPreimage_eq_of_even hp2 hf.1 heven j]
  have hC_part : ∀ x, x ∈ paryBentPosSet B f ↔ ∃ j : ZMod p, x ∈ bentPosPreimage B f j :=
    fun x ↦ ⟨fun hx ↦ ⟨paryBentDual B f x, hx, rfl⟩, fun ⟨_, hx⟩ ↦ hx.1⟩
  have hD_part : ∀ x, x ∈ paryBentNegSet B f ↔ ∃ j : ZMod p, x ∈ bentNegPreimage B f j :=
    fun x ↦ ⟨fun hx ↦ ⟨paryBentDual B f x, hx, rfl⟩, fun ⟨_, hx⟩ ↦ hx.1⟩
  refine ⟨fun hmod ↦ ?_, fun hmod ↦ ?_⟩
  · have hk1 : kswBaseFactor p (Module.finrank (ZMod p) V) = 1 := by
      simp [kswBaseFactor_def, hmod]
    simp only [hmod, ↓reduceIte] at hS0 hS1
    refine ⟨fun hdual_plus ↦ ?_, fun hf_plus ↦ ?_⟩
    · simp only [hdual_plus.2, ↓reduceIte] at hS0
      by_contra hf_not_plus
      have hf_minus : IsBentTypeMinus B f :=
        (isBentTypePlus_or_isBentTypeMinus hf.1).resolve_left hf_not_plus
      have h0_not : (0 : V) ∉ paryBentPosSet B f :=
        fun h0 ↦ Bool.noConfusion (h0.symm.trans hf_minus.2)
      refine even_card_contradiction_of_sum_eq hp2 hpos_sym h0_not (bentPosPreimage B f)
        hC_part (fun _ _ hij ↦ disjoint_bentPosPreimage B f hij) hC_sym true (j₀ := f 0) ?_
      change bentPosCharSum B f 0 = _ at hS0_decomp
      rw [hk1, inv_one, ← hS0_decomp, hS0]
      simp
    · by_contra hdual_not_plus
      have hdual_minus : IsBentTypeMinus B (paryBentDual B f) :=
        (isBentTypePlus_or_isBentTypeMinus hf.2).resolve_left hdual_not_plus
      simp only [hdual_minus.2, Bool.false_eq_true, ↓reduceIte] at hS1
      have h0_not : (0 : V) ∉ paryBentNegSet B f :=
        fun h0 ↦ Bool.noConfusion (h0.symm.trans hf_plus.2)
      refine even_card_contradiction_of_sum_eq hp2 hneg_sym h0_not (bentNegPreimage B f)
        hD_part (fun _ _ hij ↦ disjoint_bentNegPreimage B f hij) hD_sym false (j₀ := f 0) ?_
      change bentNegCharSum B f 0 = _ at hS1_decomp
      rw [hk1, inv_one, ← hS1_decomp, hS1]
      simp
  · have hkI : kswBaseFactor p (Module.finrank (ZMod p) V) = Complex.I := by
      simp [kswBaseFactor_def, hmod]
    have hinvI : (Complex.I)⁻¹ = -Complex.I := by simp
    simp only [hmod, ↓reduceIte] at hS0 hS1
    refine ⟨fun hdual_plus ↦ ?_, fun hf_minus ↦ ?_⟩
    · simp only [hdual_plus.2, ↓reduceIte] at hS1
      by_contra hf_not_minus
      have hf_plus : IsBentTypePlus B f :=
        (isBentTypePlus_or_isBentTypeMinus hf.1).resolve_right hf_not_minus
      have h0_not : (0 : V) ∉ paryBentNegSet B f :=
        fun h0 ↦ Bool.noConfusion (h0.symm.trans hf_plus.2)
      refine even_card_contradiction_of_sum_eq hp2 hneg_sym h0_not (bentNegPreimage B f)
        hD_part (fun _ _ hij ↦ disjoint_bentNegPreimage B f hij) hD_sym false (j₀ := f 0) ?_
      change bentNegCharSum B f 0 = _ at hS1_decomp
      rw [hkI, hinvI, ← hS1_decomp, hS1]
      simp
    · by_contra hdual_not_plus
      have hdual_minus : IsBentTypeMinus B (paryBentDual B f) :=
        (isBentTypePlus_or_isBentTypeMinus hf.2).resolve_left hdual_not_plus
      simp only [hdual_minus.2, Bool.false_eq_true, ↓reduceIte] at hS0
      have h0_not : (0 : V) ∉ paryBentPosSet B f :=
        fun h0 ↦ Bool.noConfusion (h0.symm.trans hf_minus.2)
      refine even_card_contradiction_of_sum_eq hp2 hpos_sym h0_not (bentPosPreimage B f)
        hC_part (fun _ _ hij ↦ disjoint_bentPosPreimage B f hij) hC_sym true (j₀ := f 0) ?_
      change bentPosCharSum B f 0 = _ at hS0_decomp
      rw [hkI, hinvI, ← hS0_decomp, hS0]
      simp

end EvennessAndCosets

end Papers.arxiv_2201_07113
