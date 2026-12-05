module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Markhinina, T. Nasybullov, "Verbal
   quandles with one parameter", arXiv:2204.11308 (v1), https://arxiv.org/abs/2204.11308.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11308.ChainNormalForm

import Mathlib.Tactic.Group

/-!
# Right-Distributivity Classification for Parameterized Verbal Quandle Words

This module establishes the complete right-distributivity classification for normal-form words
`generalWord ε w` ($W_{\varepsilon, w} = y w^{-1} y^{-\varepsilon} x^\varepsilon w$) with
$\varepsilon \in \{1, -1\}$ and $w \in \mathrm{FreeGroup}(\mathrm{Fin}(n + 1))$, formalized in Lean
with standard axioms.

Analyzing the two-chain normal form of the right self-distributivity identity `(q3)` on
$\mathrm{FreeGroup}(\mathrm{Fin}\,3 \oplus \mathrm{Fin}\,n)$ forces $\varepsilon = 1$ when
$w \notin \langle y \rangle$ and restricts $w$ to the four bounded cases (`|w| ≤ 3`) or the two
repeating alternating families `(y⁻¹ u)^k` and `(u y)^k` for $k \ge 2$. Specializing to
`yzSyllableLength w ≤ 3` recovers the $k = 1$ families.

## Main declarations

- `Papers.arxiv_2204_11308.generalWord_right_distrib_classification`: complete six-family
  right-distributivity classification for `generalWord ε w` over arbitrary parameter count $n$.
- `Papers.arxiv_2204_11308.generalWord_isQuandleOp_forall_classification`: universe-polymorphic
  classification of `generalWord ε w` inducing quandle operations on every group in `Type u`.
- `Papers.arxiv_2204_11308.generalWord_right_distrib_classification_of_yzSyllableLength_le_three`
  and `generalWord_isQuandleOp_forall_classification_of_yzSyllableLength_le_three`: specialization
  to words with `yzSyllableLength w ≤ 3`, forcing exponent $k = 1$.

## Source correspondence

`main.tex`:
- Section 2, Cases 2.2--5 (lines 144--333): right self-distributivity classification for
  $W(x, y, z) = y w(y, z)^{-1} y^{-\varepsilon} x^\varepsilon w(y, z)$ on free generators.
- Section 3 (lines 335--347): $n$-parameter right self-distributivity classification.

## Formalization notes

In `main.tex` (`arXiv:2204.11308v1`), Section 2 Case 5
(`|w(y, z)| ≥ 4`, lines 327--333) overlooked the repeating words $w = (y^{-1} u)^k$ and
$w = (u y)^k$ for $k \ge 2$, which satisfy right self-distributivity on every group and yield
`shiftedConjWord u k` and its $(u y)^k$ dual $((u^{-1} y^{-1})^k x (u y)^k)$, while Cases 1--4
(`|w(y, z)| ≤ 3`, lines 135--325) hold as stated.
-/

public section

namespace Papers.arxiv_2204_11308

/-! ### Section 1: Chain Evaluations, Exponent Bounds, and Cyclic-Shift Solutions -/

private theorem lift_yzAltProd_eq_chainVal {n : ℕ} (y : FreeGroup (Fin 3 ⊕ Fin n)) (q₀ : ℤ)
    (s_mid : List (FreeGroup (Fin n) × ℤ)) (u_m : FreeGroup (Fin n)) (q_m : ℤ) :
    FreeGroup.lift (Fin.cons y (fun i ↦ FreeGroup.of (Sum.inr i)))
      (yzAltProd q₀ (s_mid ++ [(u_m, q_m)])) = chainVal y q₀ s_mid u_m q_m := by
  have hpar : ∀ u : FreeGroup (Fin n),
      FreeGroup.lift (Fin.cons y (fun i ↦ FreeGroup.of (Sum.inr i))) (paramToYZ n u) =
        FreeGroup.map κMap (embH u) := fun u ↦ DFunLike.congr_fun
    (by ext i; simp [paramToYZ_def, κMap_def] :
      (FreeGroup.lift _).comp (paramToYZ n) = (FreeGroup.map κMap).comp (FreeGroup.map Sum.inr)) u
  simp only [yzAltProd_def, chainVal_def, tailChainVal_def, List.map_append, List.map_singleton,
    List.prod_append, List.prod_singleton, map_mul, map_zpow, FreeGroup.lift_apply_of,
    Fin.cons_zero, hpar]
  have hmid : FreeGroup.lift (Fin.cons y (fun i ↦ FreeGroup.of (Sum.inr i)))
      (s_mid.map fun p ↦ paramToYZ n p.1 * FreeGroup.of 0 ^ p.2).prod =
      (s_mid.map fun p ↦ FreeGroup.map κMap (embH p.1) * y ^ p.2).prod := by
    induction s_mid with | nil => simp | cons p tl ih => simp [hpar, ih]
  rw [hmid]; group

private theorem verbalOpN_yzAltProd_eq {n : ℕ} (ε q₀ : ℤ) (s_mid : List (FreeGroup (Fin n) × ℤ))
    (u_m : FreeGroup (Fin n)) (q_m : ℤ) (x y : FreeGroup (Fin 3 ⊕ Fin n)) :
    verbalOpN (generalWord ε (yzAltProd q₀ (s_mid ++ [(u_m, q_m)])))
      (fun i ↦ FreeGroup.of (Sum.inr i)) x y =
      (chainVal y (q₀ + ε) s_mid u_m (q_m - 1))⁻¹ * x ^ ε * chainVal y q₀ s_mid u_m q_m := by
  rw [verbalOpN_generalWord, lift_yzAltProd_eq_chainVal, show chainVal y (q₀ + ε) s_mid u_m
    (q_m - 1) = y ^ ε * chainVal y q₀ s_mid u_m q_m * y⁻¹ by
      simp only [chainVal_def, tailChainVal_def, zpow_add, zpow_sub_one]; group]; group

private theorem chainVal_map_dK {n : ℕ} (α₀ : ℤ) (s_mid : List (FreeGroup (Fin n) × ℤ))
    (u_m : FreeGroup (Fin n)) (α_m : ℤ) :
    chainVal (FreeGroup.map κMap dK) α₀ s_mid u_m α_m =
      FreeGroup.map κMap (dK ^ α₀ * midCore s_mid u_m * dK ^ α_m) := by
  have hmid :
      (s_mid.map fun p ↦ FreeGroup.map κMap (embH p.1) * FreeGroup.map κMap dK ^ p.2).prod =
      FreeGroup.map κMap (s_mid.map fun p ↦ embH p.1 * dK ^ p.2).prod := by
    induction s_mid with | nil => simp | cons p tl ih => simp [ih]
  simp [chainVal_def, tailChainVal_def, midCore_def, hmid, mul_assoc]

private theorem sum_nzNat_and_natAbs {n : ℕ} {s_mid : List (FreeGroup (Fin n) × ℤ)}
    (hs : ∀ p ∈ s_mid, p.1 ≠ 1 ∧ p.2 ≠ 0) :
    (s_mid.map fun p ↦ nzNat p.2).sum = s_mid.length ∧
      s_mid.length ≤ (s_mid.map fun p ↦ p.2.natAbs).sum ∧
      ((s_mid.map fun p ↦ p.2.natAbs).sum = s_mid.length → ∀ p ∈ s_mid, p.2 = 1 ∨ p.2 = -1) := by
  induction s_mid with
  | nil => simp
  | cons p tl ih =>
    obtain ⟨_, hp2⟩ := hs p List.mem_cons_self; have := Int.natAbs_pos.mpr hp2
    obtain ⟨h1, h2, h3⟩ := ih (fun x hx ↦ hs x (List.mem_cons_of_mem _ hx))
    refine ⟨by rw [List.map_cons, List.sum_cons, h1]; simp [nzNat_def, hp2]; omega,
      by simp; omega, fun heq x hx ↦ ?_⟩
    simp only [List.map_cons, List.sum_cons, List.length_cons] at heq
    rcases List.mem_cons.mp hx with rfl | hx'
    · have : x.2.natAbs = 1 := by omega
      omega
    · exact h3 (by omega) x hx'

private theorem list_forall_eq_of_cons_eq_concat {γ : Type*} {x : γ} {l : List γ}
    (h : x :: l = l ++ [x]) : ∀ y ∈ l, y = x := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rcases List.cons.inj (by simpa using h) with ⟨rfl, htl⟩
    exact fun y hy ↦ (List.mem_cons.mp hy).elim id (ih htl y)

private theorem midCore_shift_classification {n : ℕ} {s_mid : List (FreeGroup (Fin n) × ℤ)}
    (hs_ne : s_mid ≠ []) {u_m : FreeGroup (Fin n)} (hs : ∀ p ∈ s_mid, p.1 ≠ 1 ∧ p.2 ≠ 0)
    (hu_m : u_m ≠ 1) {δ α : ℤ} (hδ : δ ≠ 0) (hα : α = 0 ∨ α = δ) :
    embH u_m * dK ^ α * midCore s_mid u_m ≠ dK ^ α * midCore s_mid u_m * embH u_m ∧
      (embH u_m * dK ^ α * midCore s_mid u_m =
        dK ^ (α - δ) * midCore s_mid u_m * dK ^ δ * embH u_m →
        α = δ ∧ ∀ p ∈ s_mid, p = (u_m, δ)) := by
  obtain ⟨h1, hlen, hall⟩ := midPairs_props hs hu_m
  set u₀ := (midPairs s_mid u_m).1; set ps := (midPairs s_mid u_m).2
  have hps_ne : ps ≠ [] := fun h ↦ hs_ne (List.length_eq_zero_iff.mp (by rw [← hlen, h]; rfl))
  have hinj : Function.Injective (Sum.inr : Fin n → Fin 2 ⊕ Fin n) := Sum.inr_injective
  have hne_d : ∀ i : Fin n, (Sum.inr i : Fin 2 ⊕ Fin n) ≠ Sum.inl 1 := fun _ ↦ by simp
  have hn_ps : IsAltNormal ps := ⟨fun q hq ↦ (hall q hq).1,
    fun q hq ↦ (hall q (List.mem_of_mem_dropLast hq)).2⟩
  have hL0 : embH u_m * dK ^ (0 : ℤ) * midCore s_mid u_m =
      altProd Sum.inr (Sum.inl 1) (u_m * u₀) ps := by
    rw [zpow_zero, mul_one, midCore_eq_altProd, embH_def, map_mul_altProd]
  have hLd : embH u_m * dK ^ δ * midCore s_mid u_m =
      altProd Sum.inr (Sum.inl 1) u_m ((δ, u₀) :: ps) := by
    rw [midCore_eq_altProd, altProd_cons, embH_def, dK_def]
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rcases hα with rfl | rfl
    · rw [hL0, zpow_zero, one_mul, midCore_eq_altProd, embH_def,
        altProd_mul_map _ _ _ hps_ne] at heq
      exact hu_m (mul_eq_right.mp
        ((altProd_eq_iff hinj hne_d hn_ps (isAltNormal_modifyLast hn_ps _)).mp heq).1)
    · rw [hLd, mul_assoc, midCore_eq_altProd, embH_def, altProd_mul_map _ _ _ hps_ne] at heq
      have hR : dK ^ α * altProd Sum.inr (Sum.inl 1) u₀ (modifyLast ps (· * u_m)) =
          altProd Sum.inr (Sum.inl 1) 1 ((α, u₀) :: modifyLast ps (· * u_m)) := by
        rw [altProd_cons, map_one, one_mul, dK_def]
      rw [hR] at heq
      exact hu_m ((altProd_eq_iff hinj hne_d (isAltNormal_cons.mpr ⟨hδ, fun _ ↦ h1, hn_ps⟩)
        (isAltNormal_cons.mpr ⟨hδ, fun _ ↦ h1, isAltNormal_modifyLast hn_ps _⟩)).mp heq).1
  · have hn_ext : IsAltNormal (ps ++ [(δ, u_m)]) := isAltNormal_append_of_seam hps_ne
      (List.cons_ne_nil _ _) hn_ps (isAltNormal_singleton hδ u_m)
      ((hall _ (List.getLast_mem hps_ne)).2)
    have hcore_ext : midCore s_mid u_m * dK ^ δ * embH u_m =
        altProd Sum.inr (Sum.inl 1) u₀ (ps ++ [(δ, u_m)]) := by
      rw [midCore_eq_altProd, altProd_def, altProd_def]; simp [embH_def, dK_def, u₀, ps, mul_assoc]
    rcases hα with rfl | rfl
    · rw [hL0, show dK ^ ((0 : ℤ) - δ) * midCore s_mid u_m * dK ^ δ * embH u_m =
        dK ^ (-δ) * (midCore s_mid u_m * dK ^ δ * embH u_m) by group, hcore_ext] at heq
      have hR : dK ^ (-δ) * altProd Sum.inr (Sum.inl 1) u₀ (ps ++ [(δ, u_m)]) =
          altProd Sum.inr (Sum.inl 1) 1 ((-δ, u₀) :: (ps ++ [(δ, u_m)])) := by
        rw [altProd_cons, map_one, one_mul, dK_def]
      rw [hR] at heq
      have hlen_bad := congrArg List.length ((altProd_eq_iff hinj hne_d hn_ps
        (isAltNormal_cons.mpr ⟨neg_ne_zero.mpr hδ, fun _ ↦ h1, hn_ext⟩)).mp heq).2
      simp at hlen_bad; omega
    · refine ⟨rfl, ?_⟩
      rw [hLd, sub_self, zpow_zero, one_mul, hcore_ext] at heq
      obtain ⟨hum0, hshift⟩ :=
        (altProd_eq_iff hinj hne_d (isAltNormal_cons.mpr ⟨hδ, fun _ ↦ h1, hn_ps⟩) hn_ext).mp heq
      have hps_all : ∀ q ∈ ps, q = (α, u_m) :=
        list_forall_eq_of_cons_eq_concat (hum0 ▸ hshift)
      suffices ∀ l : List (FreeGroup (Fin n) × ℤ),
          (midPairs l u_m).1 = u_m → (∀ q ∈ (midPairs l u_m).2, q = (α, u_m)) →
          ∀ p ∈ l, p = (u_m, α) from this s_mid hum0.symm hps_all
      intro l; induction l with
      | nil => simp
      | cons p tl ihl =>
        rcases p with ⟨u₁, q₁⟩; intro hf hall_l x hx
        obtain ⟨hq₁, htl1⟩ := Prod.mk.inj (hall_l _ List.mem_cons_self)
        exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ Prod.ext hf hq₁)
          (ihl htl1 (fun q hq ↦ hall_l q (List.mem_cons_of_mem _ hq)) x)

private theorem yzAltProd_inv_y_pow {n : ℕ} (s_mid : List (FreeGroup (Fin n) × ℤ))
    (u : FreeGroup (Fin n)) (hs : ∀ p ∈ s_mid, p = (u, -1)) :
    yzAltProd (-1) (s_mid ++ [(u, 0)]) =
      ((FreeGroup.of 0)⁻¹ * paramToYZ n u) ^ (s_mid.length + 1) := by
  induction s_mid with
  | nil => simp [yzAltProd_def]
  | cons p tl ih =>
    rw [hs p List.mem_cons_self]
    have htl := ih (fun x hx ↦ hs x (List.mem_cons_of_mem _ hx))
    simp only [yzAltProd_def, List.cons_append, List.map_cons, List.prod_cons, List.length_cons,
      pow_succ'] at htl ⊢
    rw [← htl]; group

private theorem yzAltProd_param_y_pow {n : ℕ} (s_mid : List (FreeGroup (Fin n) × ℤ))
    (u : FreeGroup (Fin n)) (hs : ∀ p ∈ s_mid, p = (u, 1)) :
    yzAltProd 0 (s_mid ++ [(u, 1)]) =
      (paramToYZ n u * FreeGroup.of 0) ^ (s_mid.length + 1) := by
  induction s_mid with
  | nil => simp [yzAltProd_def]
  | cons p tl ih =>
    rw [hs p List.mem_cons_self]
    have htl := ih (fun x hx ↦ hs x (List.mem_cons_of_mem _ hx))
    simp only [yzAltProd_def, zpow_zero, one_mul, List.cons_append, List.map_cons, List.prod_cons,
      zpow_one, List.length_cons, pow_succ'] at htl ⊢; rw [htl]

private theorem conj_inv_pow {G : Type*} [Group G] (y x : G) (m : ℕ) :
    y * (x ^ m)⁻¹ * y⁻¹ = (y * x⁻¹ * y⁻¹) ^ m := by
  induction m with
  | zero => group
  | succ m ih =>
    rw [pow_succ', mul_inv_rev, pow_succ, ← ih]; group

private theorem generalWord_inv_y_mul_param_pow {n : ℕ} (u : FreeGroup (Fin n)) (k : ℕ) :
    generalWord 1 (((FreeGroup.of 0)⁻¹ * paramToYZ n u) ^ k) = shiftedConjWord u k := by
  rw [generalWord_def, shiftedConjWord_def, map_pow, map_mul, map_inv, yzEmbed_of_zero,
    yzEmbed_paramToYZ, zpow_neg, zpow_one, zpow_one, conj_inv_pow,
    show genY n * ((genY n)⁻¹ * paramEmbed n u)⁻¹ * (genY n)⁻¹ =
      genY n * (paramEmbed n u)⁻¹ by group]
  simp [zpow_natCast, mul_assoc]

private theorem generalWord_param_mul_y_pow {n : ℕ} (u : FreeGroup (Fin n)) (k : ℕ) :
    generalWord 1 ((paramToYZ n u * FreeGroup.of 0) ^ k) =
      ((paramEmbed n u)⁻¹ * (genY n)⁻¹) ^ k * genX n * (paramEmbed n u * genY n) ^ k := by
  rw [generalWord_def, map_pow, map_mul, yzEmbed_of_zero, yzEmbed_paramToYZ, zpow_neg, zpow_one,
    zpow_one, conj_inv_pow,
    show genY n * (paramEmbed n u * genY n)⁻¹ * (genY n)⁻¹ =
      (paramEmbed n u)⁻¹ * (genY n)⁻¹ by group]

private theorem right_distrib_yzAltProd {n : ℕ} (ε q₀ : ℤ) (hε : ε = 1 ∨ ε = -1)
    {s : List (FreeGroup (Fin n) × ℤ)} (hs_ne : s ≠ [])
    (hu_all : ∀ p ∈ s, p.1 ≠ 1) (hq_drop : ∀ p ∈ s.dropLast, p.2 ≠ 0)
    (hq3 : ∀ x y z : FreeGroup (Fin 3 ⊕ Fin n),
      verbalOpN (generalWord ε (yzAltProd q₀ s)) (fun i ↦ FreeGroup.of (Sum.inr i))
        (verbalOpN (generalWord ε (yzAltProd q₀ s)) (fun i ↦ FreeGroup.of (Sum.inr i)) x y) z =
      verbalOpN (generalWord ε (yzAltProd q₀ s)) (fun i ↦ FreeGroup.of (Sum.inr i))
        (verbalOpN (generalWord ε (yzAltProd q₀ s)) (fun i ↦ FreeGroup.of (Sum.inr i)) x z)
        (verbalOpN (generalWord ε (yzAltProd q₀ s)) (fun i ↦ FreeGroup.of (Sum.inr i)) y z)) :
    (∃ u : FreeGroup (Fin n), generalWord ε (yzAltProd q₀ s) = shiftedConjWord u 1) ∨
    (∃ u : FreeGroup (Fin n), generalWord ε (yzAltProd q₀ s) = rightParamWord u) ∨
    (∃ u : FreeGroup (Fin n), generalWord ε (yzAltProd q₀ s) = leftParamWord u) ∨
    (∃ u : FreeGroup (Fin n),
      generalWord ε (yzAltProd q₀ s) =
        (paramEmbed n u)⁻¹ * (genY n)⁻¹ * genX n * paramEmbed n u * genY n) ∨
    (∃ (u : FreeGroup (Fin n)) (k : ℕ), 2 ≤ k ∧ u ≠ 1 ∧
      yzAltProd q₀ s = ((FreeGroup.of 0)⁻¹ * paramToYZ n u) ^ k ∧
      generalWord ε (yzAltProd q₀ s) = shiftedConjWord u k) ∨
    (∃ (u : FreeGroup (Fin n)) (k : ℕ), 2 ≤ k ∧ u ≠ 1 ∧
      yzAltProd q₀ s = (paramToYZ n u * FreeGroup.of 0) ^ k ∧
      generalWord ε (yzAltProd q₀ s) =
        ((paramEmbed n u)⁻¹ * (genY n)⁻¹) ^ k * genX n * (paramEmbed n u * genY n) ^ k) := by
  let s_mid := s.dropLast; let u_m := (s.getLast hs_ne).1; let q_m := (s.getLast hs_ne).2
  have hs_decomp : s = s_mid ++ [(u_m, q_m)] := (List.dropLast_append_getLast hs_ne).symm
  have hs_mid : ∀ p ∈ s_mid, p.1 ≠ 1 ∧ p.2 ≠ 0 :=
    fun p hp ↦ ⟨hu_all p (List.mem_of_mem_dropLast hp), hq_drop p hp⟩
  have hu_m : u_m ≠ 1 := hu_all _ (List.getLast_mem hs_ne)
  rw [hs_decomp] at hq3 ⊢
  let R := midCore s_mid u_m * dK ^ q_m
  let L_B := dK * R⁻¹ * dK ^ (-q₀ - ε); let R_B := dK ^ q₀ * R; let a₂K := L_B * aK ^ ε * R_B
  have hAR : projA R = 1 := by simp [R]
  have hAL_B : projA L_B = 1 := by simp [L_B, hAR]
  have hAR_B : projA R_B = 1 := by simp [R_B, hAR]
  have haK_ne : projA (aK (n := n)) ≠ 1 := fun h ↦
    absurd (Multiplicative.ofAdd.injective (projA_aK.symm.trans h)) (by decide)
  have ha₂_ne : projA (a₂K ^ ε) ≠ 1 := by rcases hε with rfl | rfl <;> simp [a₂K, hAL_B, hAR_B]
  let P_B := altPowerDecompB hε (rb_mul_lb_ne_one hε hs_mid hu_m)
    (H_R := projH R) (by simp [R]) (by simp [R]) hAL_B hAR_B
  have hLP_pos : ∀ {x : ℤ}, 0 < x → P_B.lastPiece x = R_B := fun hx ↦
    altPowerDecompB_lastPiece_pos hε (rb_mul_lb_ne_one hε hs_mid hu_m)
      (by simp [R]) (by simp [R]) hAL_B hAR_B hx
  have hLP_le : ∀ {x : ℤ}, x ≤ 0 → P_B.lastPiece x = L_B⁻¹ := fun hx ↦
    altPowerDecompB_lastPiece_le hε (rb_mul_lb_ne_one hε hs_mid hu_m)
      (by simp [R]) (by simp [R]) hAL_B hAR_B hx
  let aG : FreeGroup (Fin 3 ⊕ Fin n) := FreeGroup.map κMap aK
  let bG : FreeGroup (Fin 3 ⊕ Fin n) := FreeGroup.of (Sum.inl 1)
  let dG : FreeGroup (Fin 3 ⊕ Fin n) := FreeGroup.map κMap dK
  let c₀ : Fin n → FreeGroup (Fin 3 ⊕ Fin n) := fun i ↦ FreeGroup.of (Sum.inr i)
  let op := verbalOpN (generalWord ε (yzAltProd q₀ (s_mid ++ [(u_m, q_m)]))) c₀
  have hL_inv : (dK ^ (q₀ + ε) * midCore s_mid u_m * dK ^ (q_m - 1))⁻¹ = L_B := by
    simp only [L_B, R, zpow_sub_one]; group
  have hop_d : ∀ x : FreeGroup (Fin 3 ⊕ Fin n),
      op x dG = FreeGroup.map κMap L_B * x ^ ε * FreeGroup.map κMap R_B := fun x ↦ by
    dsimp only [op, dG, c₀]; rw [verbalOpN_yzAltProd_eq, chainVal_map_dK, chainVal_map_dK,
      ← map_inv, hL_inv, show dK ^ q₀ * midCore s_mid u_m * dK ^ q_m = R_B by
        simp [R_B, R, mul_assoc]]
  let αL₁ := if ε = 1 then q₀ + 1 else q₀; let βL₁ := if ε = 1 then q_m - 1 else q_m
  let αL₂ := if ε = 1 then q₀ else q₀ - 1; let βL₂ := if ε = 1 then q_m else q_m - 1
  obtain ⟨m₀_L, s_L, hs_L_ne, heq_L, hnorm_L, hlen_L, hm0_L_z, hm0_L_nz, hlast_L_z, hlast_L_nz⟩ :=
    exists_twoChainAlt altPowerDecompB0 αL₁ βL₁ aK αL₂ βL₂ hs_mid hu_m
      (by rcases hε with rfl | rfl <;> simp [αL₁, αL₂]; omega) haK_ne
  obtain ⟨m₀_R, s_R, hs_R_ne, heq_R, hnorm_R, hlen_R, _, hm0_R_nz, _, hlast_R_nz⟩ :=
    exists_twoChainAlt P_B (q₀ + ε) (q_m - 1) (a₂K ^ ε) q₀ q_m hs_mid hu_m
      (by rcases hε with rfl | rfl <;> omega) ha₂_ne
  have hop_ab_pow : (op aG bG) ^ ε =
      (chainVal bG αL₁ s_mid u_m βL₁)⁻¹ * FreeGroup.map κMap aK *
        chainVal bG αL₂ s_mid u_m βL₂ := by
    dsimp only [op, aG, c₀]; rw [verbalOpN_yzAltProd_eq]
    rcases hε with rfl | rfl <;>
      simp only [αL₁, βL₁, αL₂, βL₂, ↓reduceIte, show (-1 : ℤ) = 1 ↔ False by decide] <;> group
  have hLHS_alt : op (op aG bG) dG =
      altProd κMap (Sum.inl 1) (L_B * m₀_L) (modifyLast s_L (· * R_B)) := by
    rw [hop_d, hop_ab_pow, heq_L, map_mul_altProd, altProd_mul_map _ _ _ hs_L_ne]
  have hRHS_alt : op (op aG dG) (op bG dG) = altProd κMap (Sum.inl 1) m₀_R s_R := by
    rw [show op aG dG = FreeGroup.map κMap a₂K by rw [hop_d]; simp [aG, a₂K, mul_assoc], hop_d bG]
    dsimp only [op, c₀]; rw [verbalOpN_yzAltProd_eq, ← map_zpow]; exact heq_R
  obtain ⟨hm₀_eq, hs_eq⟩ := (altProd_eq_iff κMap_injective κMap_ne_b
    (isAltNormal_modifyLast hnorm_L _) hnorm_R).mp
    (hLHS_alt.symm.trans ((hq3 aG bG dG).trans hRHS_alt))
  have hlen_eq : s_L.length = s_R.length := by simpa using congrArg List.length hs_eq
  have hlast_eq : (s_L.getLast hs_L_ne).2 * R_B = (s_R.getLast hs_R_ne).2 := by
    have hopt := congrArg List.getLast? hs_eq
    rw [List.getLast?_eq_some_getLast (modifyLast_ne_nil hs_L_ne _),
      List.getLast?_eq_some_getLast hs_R_ne, getLast_modifyLast hs_L_ne] at hopt
    exact congrArg Prod.snd (Option.some.inj hopt)
  obtain ⟨hsum_nz, hsum_le, hsum_imp⟩ := sum_nzNat_and_natAbs hs_mid
  have hlen_L' : s_L.length = nzNat (q₀ + ε) + nzNat (q_m - 1) + nzNat q₀ + nzNat q_m +
      2 * s_mid.length := by
    change s_L.length = _ at hlen_L
    simp only [altPowerDecompB0_len] at hlen_L
    rw [hlen_L, hsum_nz]
    rcases hε with rfl | rfl
    · simp [αL₁, βL₁, αL₂, βL₂]
    · simp only [αL₁, βL₁, αL₂, βL₂, show (-1 : ℤ) = 1 ↔ False by decide, ↓reduceIte,
        show q₀ - 1 = q₀ + -1 by omega]; omega
  have hlen_R' : s_R.length = (q₀ + ε).natAbs + (q_m - 1).natAbs + q₀.natAbs + q_m.natAbs +
      2 * (s_mid.map fun p ↦ p.2.natAbs).sum := by
    simpa only [P_B, altPowerDecompB_len] using hlen_R
  have hb1 := nzNat_le_natAbs (q₀ + ε); have hb2 := nzNat_le_natAbs (q_m - 1)
  have hb3 := nzNat_le_natAbs q₀; have hb4 := nzNat_le_natAbs q_m
  have hle_of_eq : ∀ x : ℤ, nzNat x = x.natAbs → x.natAbs ≤ 1 := fun x hx ↦ by
    by_cases h0 : x = 0 <;> simp [nzNat_def, h0] at hx <;> omega
  have hq₀_cases : q₀ = 0 ∨ q₀ = -ε := by
    have := hle_of_eq (q₀ + ε) (by omega); have := hle_of_eq q₀ (by omega)
    rcases hε with rfl | rfl <;> omega
  have hqm_cases : q_m = 0 ∨ q_m = 1 := by
    have := hle_of_eq (q_m - 1) (by omega); have := hle_of_eq q_m (by omega); omega
  have hmid_pm1 : ∀ p ∈ s_mid, p.2 = 1 ∨ p.2 = -1 := hsum_imp (by omega)
  have hε_one : ε = 1 := by
    rcases hε with rfl | rfl; · rfl
    exfalso; rcases hqm_cases with hqm0 | hqm1
    · have hm0_R_val : m₀_R = L_B := by
        rw [(hm0_R_nz (by omega)).1 (by omega), hLP_le (by omega), inv_inv]
      by_cases hL1 : s_mid = [] ∧ αL₁ = 0 ∧ βL₁ = 0
      · have hpA := congrArg projA (hm₀_eq.trans hm0_R_val)
        rw [map_mul, hAL_B, one_mul, hm0_L_z hL1] at hpA; exact haK_ne hpA
      · have hm0_L_val : m₀_L = (embH u_m)⁻¹ := by
          have hβ0 : βL₁ = 0 := by simp [βL₁, hqm0]
          by_cases hs_e : s_mid = []
          · rw [(hm0_L_nz hL1).2.2 hs_e hβ0]; simp only [altPowerDecompB0_lastPiece, one_mul]
          · rw [(hm0_L_nz hL1).2.1 hs_e hβ0]; simp only [altPowerDecompB0_lastPiece, one_mul]
        rw [hm0_L_val, hm0_R_val] at hm₀_eq
        exact hu_m (by simpa using congrArg projH (inv_eq_one.mp (mul_eq_left.mp hm₀_eq)))
    · have hlast_R_val : (s_R.getLast hs_R_ne).2 = R_B :=
        ((hlast_R_nz (by omega)).1 (by omega)).trans (hLP_pos (by omega))
      by_cases hL2 : s_mid = [] ∧ αL₂ = 0 ∧ βL₂ = 0
      · have hpA := congrArg projA (hlast_eq.trans hlast_R_val)
        rw [map_mul, hAR_B, mul_one, hlast_L_z hL2] at hpA; exact haK_ne hpA
      · have hlast_L_val : (s_L.getLast hs_L_ne).2 = embH u_m := by
          have hβ0 : βL₂ = 0 := by simp [βL₂, hqm1]
          by_cases hs_e : s_mid = []
          · rw [(hlast_L_nz hL2).2.2 hs_e hβ0]; simp only [altPowerDecompB0_lastPiece, one_mul]
          · rw [(hlast_L_nz hL2).2.1 hs_e hβ0]; simp only [altPowerDecompB0_lastPiece, one_mul]
        rw [hlast_L_val, hlast_R_val] at hlast_eq
        exact hu_m (by simpa using congrArg projH (mul_eq_right.mp hlast_eq))
  subst hε_one
  by_cases hs_empty : s_mid = []
  · rw [hs_empty]; rcases hq₀_cases with rfl | rfl <;> rcases hqm_cases with hqm0 | hqm1
    · exact Or.inr (Or.inr (Or.inl ⟨u_m, by simp only [hqm0, yzAltProd_def, List.nil_append,
        List.map_singleton, List.prod_singleton, zpow_zero, one_mul, mul_one, generalWord_def,
        leftParamWord_def, yzEmbed_paramToYZ]; group⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u_m, by simp only [hqm1, yzAltProd_def,
        List.nil_append, List.map_singleton, List.prod_singleton, zpow_zero, zpow_one, one_mul,
        generalWord_def, map_mul, yzEmbed_paramToYZ, yzEmbed_of_zero]; group⟩)))
    · exact Or.inl ⟨u_m, by simp only [hqm0, yzAltProd_def, List.nil_append, List.map_singleton,
        List.prod_singleton, zpow_zero, mul_one, generalWord_def, shiftedConjWord_one, map_mul,
        map_zpow, yzEmbed_of_zero, yzEmbed_paramToYZ]; group⟩
    · exact Or.inr (Or.inl ⟨u_m, by simp only [hqm1, yzAltProd_def, List.nil_append,
        List.map_singleton, List.prod_singleton, zpow_one, generalWord_def, rightParamWord_def,
        map_mul, map_zpow, yzEmbed_of_zero, yzEmbed_paramToYZ]; group⟩)
  · have hq_prev_cases : (s_mid.getLast hs_empty).2 = 1 ∨ (s_mid.getLast hs_empty).2 = -1 :=
      hmid_pm1 _ (List.getLast_mem hs_empty)
    have hlen_ge2 : 2 ≤ s_mid.length + 1 := by have := List.length_pos_iff.mpr hs_empty; omega
    rcases hqm_cases with hqm0 | hqm1
    · rw [(hlast_L_nz (fun h ↦ hs_empty h.1)).2.1 hs_empty (by simp [βL₂, hqm0]),
        (hlast_R_nz (fun h ↦ hs_empty h.1)).2.1 hs_empty hqm0] at hlast_eq
      simp only [altPowerDecompB0_lastPiece, one_mul] at hlast_eq
      have hRB_simp : R_B = dK ^ q₀ * midCore s_mid u_m := by simp [R_B, R, hqm0]
      obtain ⟨hno_comm, hshift_sol⟩ := midCore_shift_classification hs_empty hs_mid hu_m
        (δ := -1) (α := q₀) (by decide) hq₀_cases
      rcases hq_prev_cases with hqp1 | hqp_neg1
      · rw [hLP_pos (by omega), hRB_simp, ← mul_assoc] at hlast_eq; exact absurd hlast_eq hno_comm
      · rw [hLP_le (by omega), hRB_simp, show L_B⁻¹ = dK ^ (q₀ + 1) * midCore s_mid u_m * dK⁻¹ by
          simp only [L_B, R, hqm0, zpow_zero, mul_one]; group, ← mul_assoc] at hlast_eq
        obtain ⟨hq₀_val, hall_eq⟩ := hshift_sol (by simpa [sub_neg_eq_add] using hlast_eq)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u_m, s_mid.length + 1, hlen_ge2, hu_m,
          by rw [hq₀_val, hqm0]; exact yzAltProd_inv_y_pow s_mid u_m hall_eq,
          by rw [hq₀_val, hqm0, yzAltProd_inv_y_pow s_mid u_m hall_eq,
            generalWord_inv_y_mul_param_pow]⟩))))
    · rw [(hm0_L_nz (fun h ↦ hs_empty h.1)).2.1 hs_empty (by simp [βL₁, hqm1]),
        (hm0_R_nz (fun h ↦ hs_empty h.1)).2.1 hs_empty (by omega)] at hm₀_eq
      simp only [altPowerDecompB0_lastPiece, one_mul] at hm₀_eq
      have hinv_eq : embH u_m * dK ^ (q₀ + 1) * midCore s_mid u_m =
          P_B.lastPiece (s_mid.getLast hs_empty).2 * embH u_m := by
        calc embH u_m * dK ^ (q₀ + 1) * midCore s_mid u_m
            = (L_B * (embH u_m)⁻¹)⁻¹ := by simp only [L_B, R, hqm1, zpow_one]; group
          _ = P_B.lastPiece (s_mid.getLast hs_empty).2 * embH u_m := by rw [hm₀_eq, inv_inv]
      obtain ⟨hno_comm, hshift_sol⟩ := midCore_shift_classification hs_empty hs_mid hu_m
        (δ := 1) (α := q₀ + 1) (by decide) (by omega)
      rcases hq_prev_cases with hqp1 | hqp_neg1
      · rw [hLP_pos (by omega), show R_B = dK ^ q₀ * midCore s_mid u_m * dK by
          simp [R_B, R, hqm1, mul_assoc]] at hinv_eq
        obtain ⟨hq₀1_val, hall_eq⟩ := hshift_sol (by simpa [add_sub_cancel_right] using hinv_eq)
        have hq₀_zero : q₀ = 0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u_m, s_mid.length + 1, hlen_ge2, hu_m,
          by rw [hq₀_zero, hqm1]; exact yzAltProd_param_y_pow s_mid u_m hall_eq,
          by rw [hq₀_zero, hqm1, yzAltProd_param_y_pow s_mid u_m hall_eq,
            generalWord_param_mul_y_pow]⟩))))
      · rw [hLP_le (by omega), show L_B⁻¹ = dK ^ (q₀ + 1) * midCore s_mid u_m by
          simp only [L_B, R, hqm1, zpow_one]; group] at hinv_eq
        exact absurd hinv_eq hno_comm

/-! ### Section 2: Main Right-Distributivity Classification Theorems -/

private theorem isQuandleOp_freeGroup_of_forall.{u} {n : ℕ}
    (W : FreeGroup (Fin (n + 2)))
    (h : ∀ (G : Type u) [Group G] (c : Fin n → G), IsQuandleOp (verbalOpN W c)) :
    IsQuandleOp (verbalOpN W (fun i ↦ FreeGroup.of (Sum.inr i : Fin 3 ⊕ Fin n))) := by
  let e : FreeGroup (ULift.{u} (Fin 3 ⊕ Fin n)) ≃* FreeGroup (Fin 3 ⊕ Fin n) :=
    FreeGroup.freeGroupCongr Equiv.ulift
  exact (isQuandleOp_verbalOpN_congr_mulEquiv W e
    (fun i ↦ FreeGroup.of (ULift.up (Sum.inr i)))).mp
    (h (FreeGroup (ULift.{u} (Fin 3 ⊕ Fin n))) (fun i ↦ FreeGroup.of (ULift.up (Sum.inr i))))

/-- Complete six-family classification of normal-form words `generalWord ε w`
($\varepsilon \in \{1, -1\}$, $w \in \mathrm{FreeGroup}(\mathrm{Fin}(n + 1))$) whose induced
operation satisfies right self-distributivity on $\mathrm{FreeGroup}(\mathrm{Fin}\,3 \oplus
\mathrm{Fin}\,n)$ at the canonical free parameter tuple $c_0(i) = \mathrm{of}(\mathrm{inr}\,i)$. -/
theorem generalWord_right_distrib_classification {n : ℕ} (ε : ℤ)
    (w : FreeGroup (Fin (n + 1))) (hε : ε = 1 ∨ ε = -1)
    (hq3 : ∀ x y z : FreeGroup (Fin 3 ⊕ Fin n),
      verbalOpN (generalWord ε w) (fun i ↦ FreeGroup.of (Sum.inr i))
        (verbalOpN (generalWord ε w) (fun i ↦ FreeGroup.of (Sum.inr i)) x y) z =
      verbalOpN (generalWord ε w) (fun i ↦ FreeGroup.of (Sum.inr i))
        (verbalOpN (generalWord ε w) (fun i ↦ FreeGroup.of (Sum.inr i)) x z)
        (verbalOpN (generalWord ε w) (fun i ↦ FreeGroup.of (Sum.inr i)) y z)) :
    generalWord ε w = coreWord n ∨
    (∃ s : ℤ, generalWord ε w = conjPowerWord n s) ∨
    (∃ (u : FreeGroup (Fin n)) (k : ℕ), 1 ≤ k ∧ generalWord ε w = shiftedConjWord u k) ∨
    (∃ u : FreeGroup (Fin n), generalWord ε w = rightParamWord u) ∨
    (∃ u : FreeGroup (Fin n), generalWord ε w = leftParamWord u) ∨
    (∃ (u : FreeGroup (Fin n)) (k : ℕ), 1 ≤ k ∧
      generalWord ε w =
        ((paramEmbed n u)⁻¹ * (genY n)⁻¹) ^ k * genX n * (paramEmbed n u * genY n) ^ k) := by
  rcases exists_yzAltProd_decomp w with ⟨q, rfl⟩ | ⟨q₀, s, hs_ne, hu_all, hq_drop, rfl⟩
  · exact (right_distrib_of_zero_zpow ε q hε hq3).imp id Or.inl
  · rcases right_distrib_yzAltProd ε q₀ hε hs_ne hu_all hq_drop hq3 with
      ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, k, hk, _, _, h⟩ | ⟨u, k, hk, _, _, h⟩
    · exact Or.inr (Or.inr (Or.inl ⟨u, 1, le_rfl, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, h⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨u, 1, le_rfl, by simpa [mul_assoc] using h⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨u, k, by omega, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, k, by omega, h⟩))))

/-- Universe-polymorphic classification of normal-form words `generalWord ε w` inducing quandle
operations across all groups in `Type u`. -/
theorem generalWord_isQuandleOp_forall_classification.{u} {n : ℕ} (ε : ℤ)
    (w : FreeGroup (Fin (n + 1))) (hε : ε = 1 ∨ ε = -1)
    (h : ∀ (G : Type u) [Group G] (c : Fin n → G),
      IsQuandleOp (verbalOpN (generalWord ε w) c)) :
    generalWord ε w = coreWord n ∨
    (∃ s : ℤ, generalWord ε w = conjPowerWord n s) ∨
    (∃ (u : FreeGroup (Fin n)) (k : ℕ), 1 ≤ k ∧ generalWord ε w = shiftedConjWord u k) ∨
    (∃ u : FreeGroup (Fin n), generalWord ε w = rightParamWord u) ∨
    (∃ u : FreeGroup (Fin n), generalWord ε w = leftParamWord u) ∨
    (∃ (u : FreeGroup (Fin n)) (k : ℕ), 1 ≤ k ∧
      generalWord ε w =
        ((paramEmbed n u)⁻¹ * (genY n)⁻¹) ^ k * genX n * (paramEmbed n u * genY n) ^ k) :=
  generalWord_right_distrib_classification ε w hε
    (isQuandleOp_freeGroup_of_forall (generalWord ε w) h).right_distrib

/-- Bounded-syllable specialization (`yzSyllableLength w ≤ 3`): right self-distributivity forces
exponent $k = 1$ in the shifted-conjugation families. -/
theorem generalWord_right_distrib_classification_of_yzSyllableLength_le_three {n : ℕ} (ε : ℤ)
    (w : FreeGroup (Fin (n + 1))) (hε : ε = 1 ∨ ε = -1) (hlen : yzSyllableLength w ≤ 3)
    (hq3 : ∀ x y z : FreeGroup (Fin 3 ⊕ Fin n),
      verbalOpN (generalWord ε w) (fun i ↦ FreeGroup.of (Sum.inr i))
        (verbalOpN (generalWord ε w) (fun i ↦ FreeGroup.of (Sum.inr i)) x y) z =
      verbalOpN (generalWord ε w) (fun i ↦ FreeGroup.of (Sum.inr i))
        (verbalOpN (generalWord ε w) (fun i ↦ FreeGroup.of (Sum.inr i)) x z)
        (verbalOpN (generalWord ε w) (fun i ↦ FreeGroup.of (Sum.inr i)) y z)) :
    generalWord ε w = coreWord n ∨
    (∃ s : ℤ, generalWord ε w = conjPowerWord n s) ∨
    (∃ u : FreeGroup (Fin n), generalWord ε w = shiftedConjWord u 1) ∨
    (∃ u : FreeGroup (Fin n), generalWord ε w = rightParamWord u) ∨
    (∃ u : FreeGroup (Fin n), generalWord ε w = leftParamWord u) ∨
    (∃ u : FreeGroup (Fin n),
      generalWord ε w =
        (paramEmbed n u)⁻¹ * (genY n)⁻¹ * genX n * paramEmbed n u * genY n) := by
  rcases exists_yzAltProd_decomp w with ⟨q, rfl⟩ | ⟨q₀, s, hs_ne, hu_all, hq_drop, rfl⟩
  · exact (right_distrib_of_zero_zpow ε q hε hq3).imp id Or.inl
  · rcases right_distrib_yzAltProd ε q₀ hε hs_ne hu_all hq_drop hq3 with
      h | h | h | h | ⟨u, k, hk, hu, hw, _⟩ | ⟨u, k, hk, hu, hw, _⟩
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · rw [hw, yzSyllableLength_inv_y_mul_param_pow hu k (by omega)] at hlen; omega
    · rw [hw, yzSyllableLength_param_mul_y_pow hu (by omega)] at hlen; omega

/-- Universe-polymorphic bounded-syllable specialization (`yzSyllableLength w ≤ 3`) for normal-form
words inducing quandle operations across all groups in `Type u`. -/
theorem generalWord_isQuandleOp_forall_classification_of_yzSyllableLength_le_three.{u} {n : ℕ}
    (ε : ℤ) (w : FreeGroup (Fin (n + 1))) (hε : ε = 1 ∨ ε = -1)
    (hlen : yzSyllableLength w ≤ 3)
    (h : ∀ (G : Type u) [Group G] (c : Fin n → G),
      IsQuandleOp (verbalOpN (generalWord ε w) c)) :
    generalWord ε w = coreWord n ∨
    (∃ s : ℤ, generalWord ε w = conjPowerWord n s) ∨
    (∃ u : FreeGroup (Fin n), generalWord ε w = shiftedConjWord u 1) ∨
    (∃ u : FreeGroup (Fin n), generalWord ε w = rightParamWord u) ∨
    (∃ u : FreeGroup (Fin n), generalWord ε w = leftParamWord u) ∨
    (∃ u : FreeGroup (Fin n),
      generalWord ε w =
        (paramEmbed n u)⁻¹ * (genY n)⁻¹ * genX n * paramEmbed n u * genY n) :=
  generalWord_right_distrib_classification_of_yzSyllableLength_le_three ε w hε hlen
    (isQuandleOp_freeGroup_of_forall (generalWord ε w) h).right_distrib

end Papers.arxiv_2204_11308
