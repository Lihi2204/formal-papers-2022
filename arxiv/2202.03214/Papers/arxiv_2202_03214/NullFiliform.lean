module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ceballos, David A. Towers, "Abelian
   subalgebras and ideals of maximal dimension in Zinbiel algebras", arXiv:2202.03214,
   https://arxiv.org/abs/2202.03214, DOI: https://doi.org/10.1080/00927872.2022.2134409.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2202_03214.AdaptedBasis

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring

/-!
# Null-Filiform Zinbiel Algebras: Structure Theorem and Maximal Abelian Invariants

Direct proof of the binomial multiplication law for null-filiform Zinbiel algebras over an
arbitrary field $F$ (`nullFiliform_basis_formula`, proving Adashev–Khudoyberdiyev–Omirov
Theorem 2.4 under standard Lean axioms) and Proposition  (`main.tex`:193–209
of Ceballos–Towers, `arXiv:2202.03214`) over any characteristic-zero field and specialized to
$\mathbb{C}$: $\alpha(Z) = \beta(Z) = n - \lfloor n / 2 \rfloor$ and uniqueness of the maximal
abelian ideal.

## Main declarations

- `Papers.arxiv_2202_03214.nullFiliform_basis_formula`
- `Papers.arxiv_2202_03214.nullfiliform_alphaInv_charZero`,
  `Papers.arxiv_2202_03214.nullfiliform_betaInv_charZero`,
  `Papers.arxiv_2202_03214.nullfiliform_ideal_not_le_contains_lowerSeries_half`,
  `Papers.arxiv_2202_03214.nullfiliform_unique_max_abelianIdeal_charZero`
- `Papers.arxiv_2202_03214.nullfiliform_alphaInv`,
  `Papers.arxiv_2202_03214.nullfiliform_betaInv`,
  `Papers.arxiv_2202_03214.nullfiliform_unique_max_abelianIdeal`,
  `Papers.arxiv_2202_03214.nullfiliform`

## Source correspondence

- `main.tex` (`arXiv:2202.03214`):
  - Section 4, Proposition  and its proof (L193–209).
-/

public section

namespace Papers.arxiv_2202_03214

/-! ### 1. Binomial multiplication table of a null-filiform Zinbiel algebra -/

section NullFiliformStructure

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A] [Module.Finite F A]

/-- Over an arbitrary field `F`, every `n`-dimensional null-filiform (`IsPFiliform Z 0`) Zinbiel
algebra `Z` admits a basis `b : Module.Basis (Fin n) F A` such that:
1. `[b 0, b i] = b (i + 1)` for `i + 1 < n`;
2. `lowerSeries Z k` (`k ≥ 1`) is spanned by `{b j | k - 1 ≤ j.1}`;
3. `[b i, b j] = C_{i+j+1}^{j+1} • b (i + j + 1)` when `i + j + 1 < n` (matching
   `[e_I, e_J] = C_{I+J-1}^J e_{I+J}` in 1-indexed notation) and `0` when `n ≤ i + j + 1`. -/
theorem nullFiliform_basis_formula {Z : ZinbielAlgebra F A} (hZ : IsPFiliform Z 0) :
    ∃ b : Module.Basis (Fin (Module.finrank F A)) F A,
      (∀ (i : ℕ) (hi1 : i + 1 < Module.finrank F A),
        Z.prec (b ⟨0, by omega⟩) (b ⟨i, by omega⟩) = b ⟨i + 1, hi1⟩) ∧
      (∀ k : ℕ, 1 ≤ k →
        lowerSeries Z k =
          Submodule.span F {x : A | ∃ j : Fin (Module.finrank F A), k - 1 ≤ j.1 ∧ x = b j}) ∧
      (∀ i j : Fin (Module.finrank F A),
        Z.prec (b i) (b j) =
          if hlt : i.1 + j.1 + 1 < Module.finrank F A then
            ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : F) • b ⟨i.1 + j.1 + 1, hlt⟩
          else 0) := by
  set n := Module.finrank F A
  obtain ⟨b, _, _, hb_step⟩ := hZ.exists_basis_prec_eq_succ
  have hbot : lowerSeries Z (n + 1) = ⊥ := by
    simpa using hZ.lowerSeries_eq_bot
  have hb_mem_ls : ∀ j : Fin n, b j ∈ lowerSeries Z (j.1 + 1) := by
    intro ⟨j, hj⟩
    induction j with
    | zero => rw [lowerSeries_one]; exact Submodule.mem_top
    | succ j ih =>
      have hj' : j + 1 < Module.finrank F A := hj
      rw [← hb_step j (Nat.zero_le j) hj']
      exact prec_left_mem_lowerSeries_succ (k := j + 1) (by omega)
        (b ⟨0, by omega⟩) (ih (by omega))
  have hmul_sum : ∀ s : ℕ, ∀ i j : Fin n, i.1 + j.1 = s →
      Z.prec (b i) (b j) =
        if hlt : i.1 + j.1 + 1 < n then
          ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : F) • b ⟨i.1 + j.1 + 1, hlt⟩
        else 0 := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro ⟨i, hi⟩ ⟨j, hj⟩ hs
      dsimp only at hs ⊢
      rcases i with _ | i
      · split_ifs with hlt
        · simp only [zero_add] at hlt ⊢
          rw [hb_step j (Nat.zero_le j) hlt, Nat.choose_self, Nat.cast_one, one_smul]
        · have hmem := prec_left_mem_lowerSeries_succ (by omega) (b ⟨0, hi⟩) (hb_mem_ls ⟨j, hj⟩)
          have hle : n + 1 ≤ j + 1 + 1 := by omega
          have h0 := lowerSeries_antitone Z hle hmem
          rwa [hbot, Submodule.mem_bot] at h0
      · split_ifs with hlt
        · have hstep0 := hb_step i (Nat.zero_le i) hi
          rw [← hstep0, Z.prec_prec]
          have hlt1 : i + j + 1 < n := by omega
          have hlt2 : j + i + 1 < n := by omega
          have ih1 := ih (i + j) (by omega) ⟨i, by omega⟩ ⟨j, hj⟩ rfl
          have ih2 := ih (j + i) (by omega) ⟨j, hj⟩ ⟨i, by omega⟩ rfl
          dsimp only at ih1 ih2
          simp only [hlt1, hlt2, ↓reduceDIte] at ih1 ih2
          have hfin_eq : (⟨j + i + 1, hlt2⟩ : Fin n) = ⟨i + j + 1, hlt1⟩ :=
            Fin.ext (by simp [Nat.add_comm])
          have hstep1 := hb_step (i + j + 1) (Nat.zero_le _) (by omega : i + j + 1 + 1 < n)
          rw [ih1, ih2, hfin_eq, ← add_smul, map_smul, hstep1]
          have hfin_eq2 : (⟨i + j + 1 + 1, by omega⟩ : Fin n) = ⟨i + 1 + j + 1, hlt⟩ :=
            Fin.ext (by simp; omega)
          rw [hfin_eq2]
          congr 1
          rw [← Nat.cast_add, show j + i + 1 = i + j + 1 by omega,
            Nat.add_comm (Nat.choose (i + j + 1) (j + 1)) (Nat.choose (i + j + 1) (i + 1))]
          have hsymm : Nat.choose (i + j + 1) (i + 1) = Nat.choose (i + j + 1) j := by
            have := Nat.choose_symm_add (a := i + 1) (b := j)
            rwa [show i + 1 + j = i + j + 1 by omega] at this
          rw [hsymm, ← Nat.choose_succ_succ' (i + j + 1) j,
            show i + 1 + j + 1 = i + j + 1 + 1 by omega]
        · have hmem := prec_mem_lowerSeries (Z := Z) (i := i + 1 + 1) (j := j + 1)
            (by omega) (by omega) (hb_mem_ls ⟨i + 1, hi⟩) (hb_mem_ls ⟨j, hj⟩)
          have hle : n + 1 ≤ (i + 1 + 1) + (j + 1) := by omega
          have h0 := lowerSeries_antitone Z hle hmem
          rwa [hbot, Submodule.mem_bot] at h0
  have hls_span : ∀ k : ℕ, 1 ≤ k →
      lowerSeries Z k =
        Submodule.span F {x : A | ∃ j : Fin n, k - 1 ≤ j.1 ∧ x = b j} := by
    intro k hk1
    by_cases hle_n : k ≤ n
    · let S : Submodule F A := Submodule.span F {x : A | ∃ j : Fin n, k - 1 ≤ j.1 ∧ x = b j}
      have hS_le : S ≤ lowerSeries Z k := by
        rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        exact lowerSeries_antitone Z (by omega : k ≤ j.1 + 1) (hb_mem_ls j)
      let idxEquiv : Fin (n + 1 - k) → Fin n := fun m ↦ ⟨k - 1 + m.1, by omega⟩
      have hinj : Function.Injective idxEquiv := fun a c hac ↦
        Fin.ext (by have := Fin.ext_iff.mp hac; dsimp [idxEquiv] at this; omega)
      have hrng : Set.range (b ∘ idxEquiv) = {x : A | ∃ j : Fin n, k - 1 ≤ j.1 ∧ x = b j} := by
        ext x
        simp only [Set.mem_range, Function.comp_apply]
        refine ⟨fun ⟨m, hm⟩ ↦ ⟨idxEquiv m, by dsimp [idxEquiv]; omega, hm.symm⟩, ?_⟩
        rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j.1 - (k - 1), by omega⟩, by congr 1; ext; dsimp [idxEquiv]; omega⟩
      have hli_sub : LinearIndependent F (b ∘ idxEquiv) :=
        b.linearIndependent.comp idxEquiv hinj
      have hdim_S : Module.finrank F S = n + 1 - k := by
        change Module.finrank F (Submodule.span F _) = _
        rw [← hrng, finrank_span_eq_card hli_sub, Fintype.card_fin]
      have hdim_ls : Module.finrank F (lowerSeries Z k) = n + 1 - k := by
        rcases eq_or_lt_of_le hk1 with rfl | hk2
        · rw [lowerSeries_one, finrank_top]; omega
        · obtain ⟨_, _, hdim⟩ := isPFiliform_iff.mp hZ
          have hd := hdim k hk2 (by omega)
          omega
      exact (Submodule.eq_of_le_of_finrank_eq hS_le (hdim_S.trans hdim_ls.symm)).symm
    · have hls_bot : lowerSeries Z k = ⊥ :=
        le_bot_iff.mp (hbot ▸ lowerSeries_antitone Z (by omega : n + 1 ≤ k))
      have hset_empty : {x : A | ∃ j : Fin n, k - 1 ≤ j.1 ∧ x = b j} = ∅ := by
        ext x
        refine ⟨fun ⟨j, hj, _⟩ ↦ by have := j.2; omega, False.elim⟩
      rw [hls_bot, hset_empty, Submodule.span_empty]
  exact ⟨b, fun i hi1 ↦ hb_step i (Nat.zero_le i) hi1, hls_span, fun i j ↦ hmul_sum _ i j rfl⟩

end NullFiliformStructure

/-! ### 2. Null-filiform invariants and unique maximal abelian ideal -/

section NullFiliformCharZero

variable {F A : Type*} [Field F] [CharZero F] [AddCommGroup A] [Module F A] [Module.Finite F A]

omit [CharZero F] in
private theorem isAbelian_lowerSeries_half_add_one {Z : ZinbielAlgebra F A}
    (hZ : IsPFiliform Z 0) :
    IsIdeal Z (lowerSeries Z (Module.finrank F A / 2 + 1)) ∧
    IsAbelian Z (lowerSeries Z (Module.finrank F A / 2 + 1)) ∧
    Module.finrank F (lowerSeries Z (Module.finrank F A / 2 + 1)) =
      Module.finrank F A - Module.finrank F A / 2 := by
  set n := Module.finrank F A
  have hbot : lowerSeries Z (n + 1) = ⊥ := by simpa using hZ.lowerSeries_eq_bot
  refine ⟨isIdeal_lowerSeries Z (n / 2 + 1), isAbelian_iff.mpr fun x hx y hy ↦ ?_, ?_⟩
  · have hmem := prec_mem_lowerSeries (Z := Z) (i := n / 2 + 1) (j := n / 2 + 1)
      (by omega) (by omega) hx hy
    have hle : n + 1 ≤ (n / 2 + 1) + (n / 2 + 1) := by omega
    have h0 := lowerSeries_antitone Z hle hmem
    rwa [hbot, Submodule.mem_bot] at h0
  · rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · have hle := Submodule.finrank_le (lowerSeries Z (n / 2 + 1))
      omega
    · rcases eq_or_lt_of_le (show 1 ≤ n by omega) with hn1 | hn2
      · rw [show n / 2 + 1 = 1 by omega, lowerSeries_one, finrank_top]
        omega
      · obtain ⟨_, _, hdim⟩ := isPFiliform_iff.mp hZ
        have hd := hdim (n / 2 + 1) (by omega) (by omega)
        omega

/-- For any finite-dimensional null-filiform Zinbiel algebra `Z` over a characteristic-zero field
`F`, `α(Z) = n - ⌊n / 2⌋`. -/
theorem nullfiliform_alphaInv_charZero {Z : ZinbielAlgebra F A} (hZ : IsPFiliform Z 0) :
    alphaInv Z = Module.finrank F A - Module.finrank F A / 2 := by
  set n := Module.finrank F A
  obtain ⟨hid_half, hab_half, hdim_half⟩ := isAbelian_lowerSeries_half_add_one hZ
  obtain ⟨b, _, hls_span, hmul⟩ := nullFiliform_basis_formula hZ
  refine le_antisymm ?_ ?_
  · rw [alphaInv_le_iff]
    intro S _ hab
    let c : A →ₗ[F] Fin n → F := b.equivFun.toLinearMap
    have hc_sum : ∀ x : A, ∑ i : Fin n, c x i • b i = x := fun x ↦ b.sum_equivFun x
    have hc_self : ∀ i j : Fin n, c (b i) j = if i = j then 1 else 0 := by
      intro i j
      change b.equivFun (b i) j = _
      rw [b.equivFun_apply, b.repr_self, Finsupp.single_apply]
    have hle_half : S ≤ lowerSeries Z (n / 2 + 1) := by
      intro x hxS
      rw [hls_span (n / 2 + 1) (by omega)]
      have hcoord_zero : ∀ k : Fin n, k.1 < n / 2 → c x k = 0 := by
        by_contra hnot
        push Not at hnot
        let P : ℕ → Prop := fun m ↦ ∃ hm : m < n, m < n / 2 ∧ c x ⟨m, hm⟩ ≠ 0
        have hexP : ∃ m, P m := by
          rcases hnot with ⟨k, hk, hne⟩
          exact ⟨k.1, k.2, hk, hne⟩
        classical
        let m := Nat.find hexP
        obtain ⟨hm_lt_n, hm_half, hm_ne⟩ : P m := Nat.find_spec hexP
        have hm_min : ∀ k : Fin n, k.1 < m → c x k = 0 := by
          intro k hlt
          by_contra hkne
          exact Nat.find_min hexP hlt ⟨k.2, by omega, hkne⟩
        have hxx0 : Z.prec x x = 0 := isAbelian_iff.mp hab x hxS x hxS
        have hlt_2m1 : m + m + 1 < n := by omega
        let idx : Fin n := ⟨m + m + 1, hlt_2m1⟩
        have hrepr0 : c (Z.prec x x) idx = 0 := by rw [hxx0, map_zero, Pi.zero_apply]
        have hexp : Z.prec x x =
            ∑ i : Fin n, ∑ j : Fin n, (c x i * c x j) • Z.prec (b i) (b j) := by
          calc Z.prec x x
              = Z.prec (∑ i : Fin n, c x i • b i) (∑ j : Fin n, c x j • b j) := by
                rw [hc_sum x]
            _ = ∑ i : Fin n, ∑ j : Fin n, (c x i * c x j) • Z.prec (b i) (b j) := by
                rw [LinearMap.map_sum₂]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [map_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [LinearMap.map_smul₂, map_smul, smul_smul]
        let mFin : Fin n := ⟨m, hm_lt_n⟩
        have hsingle : c (Z.prec x x) idx =
            c x mFin * c x mFin * ((Nat.choose (m + m + 1) (m + 1) : ℕ) : F) := by
          rw [hexp, map_sum, Finset.sum_apply]
          trans (∑ i : Fin n, ∑ j : Fin n, (c x i * c x j) * c (Z.prec (b i) (b j)) idx)
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_sum, Finset.sum_apply]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, Pi.smul_apply, smul_eq_mul]
          · rw [Finset.sum_eq_single mFin]
            · rw [Finset.sum_eq_single mFin]
              · have hmul_m : Z.prec (b mFin) (b mFin) =
                    ((Nat.choose (m + m + 1) (m + 1) : ℕ) : F) • b idx := by
                  rw [hmul mFin mFin]
                  dsimp [mFin, idx]
                  split_ifs with h
                  · rfl
                  · exact (h hlt_2m1).elim
                rw [hmul_m, map_smul, Pi.smul_apply, smul_eq_mul, hc_self idx idx]
                simp
              · intro j _ hjm
                have hjm_val : j.1 ≠ m := fun heq ↦ hjm (Fin.ext heq)
                rcases lt_or_gt_of_ne hjm_val with hlt | hgt
                · rw [hm_min j hlt, mul_zero, zero_mul]
                · rw [hmul mFin j]
                  split_ifs with hlt'
                  · have hne_idx : (⟨mFin.1 + j.1 + 1, hlt'⟩ : Fin n) ≠ idx := by
                      intro h; have := Fin.ext_iff.mp h; dsimp [mFin, idx] at this; omega
                    rw [map_smul, Pi.smul_apply, smul_eq_mul, hc_self _ idx]
                    simp [hne_idx]
                  · rw [map_zero, Pi.zero_apply, mul_zero]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro i _ him
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              have him_val : i.1 ≠ m := fun heq ↦ him (Fin.ext heq)
              rcases lt_or_gt_of_ne him_val with hlt | hgt
              · rw [hm_min i hlt, zero_mul, zero_mul]
              · rcases lt_or_ge j.1 m with hlt_j | hge_j
                · rw [hm_min j hlt_j, mul_zero, zero_mul]
                · rw [hmul i j]
                  split_ifs with hlt'
                  · have hne_idx : (⟨i.1 + j.1 + 1, hlt'⟩ : Fin n) ≠ idx := by
                      intro h; have := Fin.ext_iff.mp h; dsimp [idx] at this; omega
                    rw [map_smul, Pi.smul_apply, smul_eq_mul, hc_self _ idx]
                    simp [hne_idx]
                  · rw [map_zero, Pi.zero_apply, mul_zero]
            · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsingle] at hrepr0
        have hchoose_ne : ((Nat.choose (m + m + 1) (m + 1) : ℕ) : F) ≠ 0 := by
          exact_mod_cast Nat.choose_ne_zero (by omega : m + 1 ≤ m + m + 1)
        rcases mul_eq_zero.mp hrepr0 with hmm | hch
        · rcases mul_eq_zero.mp hmm with hm1 | hm2 <;> exact hm_ne ‹_›
        · exact hchoose_ne hch
      have hx_eq : x = ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ n / 2 ≤ j.1),
          c x i • b i := by
        conv_lhs => rw [← hc_sum x]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj_not ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj_not
        rw [hcoord_zero j hj_not, zero_smul]
      rw [hx_eq]
      refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ (c x j) ?_
      have hj_ge := (Finset.mem_filter.mp hj).2
      exact Submodule.subset_span ⟨j, by omega, rfl⟩
    exact (Submodule.finrank_mono hle_half).trans hdim_half.le
  · rw [← hdim_half]
    exact finrank_le_alphaInv hid_half.isSubalgebra hab_half

/-- For any finite-dimensional null-filiform Zinbiel algebra `Z` over a characteristic-zero field
`F`, `β(Z) = n - ⌊n / 2⌋`. -/
theorem nullfiliform_betaInv_charZero {Z : ZinbielAlgebra F A} (hZ : IsPFiliform Z 0) :
    betaInv Z = Module.finrank F A - Module.finrank F A / 2 := by
  obtain ⟨hid_half, hab_half, hdim_half⟩ := isAbelian_lowerSeries_half_add_one hZ
  refine le_antisymm ?_ ?_
  · exact (betaInv_le_alphaInv Z).trans (nullfiliform_alphaInv_charZero hZ).le
  · rw [← hdim_half]
    exact finrank_le_betaInv hid_half hab_half

/-- Over a characteristic-zero field `F`, any ideal `I` of an `n`-dimensional (`n ≥ 2`)
null-filiform Zinbiel algebra `Z` not contained in `lowerSeries Z (n / 2 + 1)` contains
`lowerSeries Z (n / 2)` via iterated left multiplication on the minimal nonzero coordinate
`j < n / 2`, and is therefore non-abelian. -/
theorem nullfiliform_ideal_not_le_contains_lowerSeries_half {Z : ZinbielAlgebra F A}
    (hZ : IsPFiliform Z 0) (h2 : 2 ≤ Module.finrank F A)
    {I : Submodule F A} (hI : IsIdeal Z I)
    (hnot : ¬ (I ≤ lowerSeries Z (Module.finrank F A / 2 + 1))) :
    lowerSeries Z (Module.finrank F A / 2) ≤ I ∧ ¬ IsAbelian Z I := by
  set n := Module.finrank F A
  obtain ⟨b, hb_step, hls_span, hmul⟩ := nullFiliform_basis_formula hZ
  let c : A →ₗ[F] Fin n → F := b.equivFun.toLinearMap
  have hc_sum : ∀ x : A, ∑ i : Fin n, c x i • b i = x := fun x ↦ b.sum_equivFun x
  obtain ⟨e, heI, he_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  have hex_j : ∃ j : ℕ, ∃ hj : j < n, j < n / 2 ∧ c e ⟨j, hj⟩ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    refine he_not ?_
    rw [hls_span (n / 2 + 1) (by omega)]
    have he_eq : e = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ n / 2 ≤ k.1),
        c e k • b k := by
      conv_lhs => rw [← hc_sum e]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk_not ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk_not
      rw [hnone k.1 k.2 hk_not, zero_smul]
    rw [he_eq]
    exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨k, by have := (Finset.mem_filter.mp hk).2; omega, rfl⟩)
  classical
  let j := Nat.find hex_j
  obtain ⟨hj_n, hj_half, hj_ne⟩ := Nat.find_spec hex_j
  have hj_min : ∀ k : Fin n, k.1 < j → c e k = 0 := by
    intro k hlt
    by_contra hkne
    exact Nat.find_min hex_j hlt ⟨k.2, by omega, hkne⟩
  let e₀ : A := b ⟨0, by omega⟩
  have hiter_mem : ∀ ℓ : ℕ, iterLeft Z e₀ e ℓ ∈ I := by
    intro ℓ
    induction ℓ with
    | zero => rw [iterLeft_zero]; exact heI
    | succ ℓ ihℓ => rw [iterLeft_succ]; exact (isIdeal_iff.mp hI _ ihℓ e₀).2
  have hiter_eq : ∀ ℓ : ℕ, j + ℓ < n →
      iterLeft Z e₀ e ℓ =
        ∑ m ∈ Finset.Ico j (n - ℓ),
          if hm_n : m + ℓ < n then c e ⟨m, by omega⟩ • b ⟨m + ℓ, hm_n⟩ else 0 := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro _
      simp only [iterLeft_zero, Nat.sub_zero, add_zero]
      conv_lhs => rw [← hc_sum e]
      have hbij : (∑ m ∈ Finset.Ico j n,
          if hm_n : m < n then c e ⟨m, hm_n⟩ • b ⟨m, hm_n⟩ else 0) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j ≤ k.1), c e k • b k := by
        refine Finset.sum_bij (fun m hm ↦ ⟨m, (Finset.mem_Ico.mp hm).2⟩)
          (fun m hm ↦ by simp [(Finset.mem_Ico.mp hm).1])
          (fun a _ a' _ haa' ↦ by simpa using Fin.ext_iff.mp haa')
          (fun k hk ↦ ⟨k.1, Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.2⟩, rfl⟩)
          (fun m hm ↦ by simp [(Finset.mem_Ico.mp hm).2])
      rw [hbij]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk_not ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk_not
      rw [hj_min k hk_not, zero_smul]
    | succ ℓ ihℓ =>
      intro hjℓ
      rw [iterLeft_succ, ihℓ (by omega), map_sum]
      have hsub_eq : n - ℓ = (n - (ℓ + 1)) + 1 := by omega
      rw [hsub_eq, Finset.sum_Ico_succ_top (by omega : j ≤ n - (ℓ + 1))]
      have hlast_zero :
          Z.prec e₀ (if hm_n : n - (ℓ + 1) + ℓ < n then
            c e ⟨n - (ℓ + 1), by omega⟩ • b ⟨n - (ℓ + 1) + ℓ, hm_n⟩ else 0) = 0 := by
        have hm_n : n - (ℓ + 1) + ℓ < n := by omega
        simp only [hm_n, ↓reduceDIte, map_smul]
        have hidx : (⟨n - (ℓ + 1) + ℓ, hm_n⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        have hmul0 : Z.prec e₀ (b ⟨n - 1, by omega⟩) = 0 := by
          rw [hmul ⟨0, by omega⟩ ⟨n - 1, by omega⟩]
          split_ifs with hlt
          · exfalso; dsimp at hlt; omega
          · rfl
        rw [hidx, hmul0, smul_zero]
      rw [hlast_zero, add_zero]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < n - (ℓ + 1) := (Finset.mem_Ico.mp hm).2
      have hm1 : m + ℓ < n := by omega
      have hm2 : m + (ℓ + 1) < n := by omega
      simp only [hm1, hm2, ↓reduceDIte]
      rw [map_smul, hb_step (m + ℓ) (by omega)]
      congr 2
  have hb_in_I : ∀ d : ℕ, d < n - j → b ⟨n - 1 - d, by omega⟩ ∈ I := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ihd =>
      intro hd
      let ℓ := n - 1 - d - j
      have hjℓ : j + ℓ = n - 1 - d := by omega
      have hmem := hiter_mem ℓ
      rw [hiter_eq ℓ (by omega)] at hmem
      have hIco_eq : Finset.Ico j (n - ℓ) = insert j (Finset.Ico (j + 1) (n - ℓ)) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco_eq, Finset.sum_insert (by simp)] at hmem
      have htail_in_I :
          (∑ m ∈ Finset.Ico (j + 1) (n - ℓ),
            if hm_n : m + ℓ < n then c e ⟨m, by omega⟩ • b ⟨m + ℓ, hm_n⟩ else 0) ∈ I := by
        refine Submodule.sum_mem _ fun m hm ↦ ?_
        obtain ⟨hm_ge, hm_lt⟩ := Finset.mem_Ico.mp hm
        have hm_n : m + ℓ < n := by omega
        simp only [hm_n, ↓reduceDIte]
        refine I.smul_mem _ ?_
        let d' := n - 1 - (m + ℓ)
        have hd'_lt : d' < d := by omega
        have hfin_eq : (⟨m + ℓ, hm_n⟩ : Fin n) = ⟨n - 1 - d', by omega⟩ :=
          Fin.ext (by simp [d']; omega)
        rw [hfin_eq]
        exact ihd d' hd'_lt (by omega)
      have hlead := I.sub_mem hmem htail_in_I
      rw [add_sub_cancel_right] at hlead
      have hj_lt_n : j + ℓ < n := by omega
      simp only [hj_lt_n, ↓reduceDIte] at hlead
      have hbm := (Submodule.smul_mem_iff I hj_ne).mp hlead
      have hfin_eq : (⟨j + ℓ, hj_lt_n⟩ : Fin n) = ⟨n - 1 - d, by omega⟩ :=
        Fin.ext (by simp [hjℓ])
      rwa [← hfin_eq]
  have hls_le_I : lowerSeries Z (n / 2) ≤ I := by
    rw [hls_span (n / 2) (by omega), Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    have hfin_eq : k = ⟨n - 1 - (n - 1 - k.1), by have := k.2; omega⟩ :=
      Fin.ext (by have := k.2; simp; omega)
    rw [hfin_eq]
    exact hb_in_I (n - 1 - k.1) (by have := k.2; omega)
  refine ⟨hls_le_I, fun habI ↦ ?_⟩
  let idx_h : Fin n := ⟨n / 2 - 1, by omega⟩
  have hmem_h : b idx_h ∈ I := hls_le_I <| by
    rw [hls_span (n / 2) (by omega)]
    exact Submodule.subset_span ⟨idx_h, le_rfl, rfl⟩
  have hsq0 : Z.prec (b idx_h) (b idx_h) = 0 := isAbelian_iff.mp habI _ hmem_h _ hmem_h
  have hlt_sq : idx_h.1 + idx_h.1 + 1 < n := by dsimp [idx_h]; omega
  have hmul_h : Z.prec (b idx_h) (b idx_h) =
      ((Nat.choose (idx_h.1 + idx_h.1 + 1) (idx_h.1 + 1) : ℕ) : F) •
        b ⟨idx_h.1 + idx_h.1 + 1, hlt_sq⟩ := by
    rw [hmul idx_h idx_h]
    split_ifs with h
    · rfl
    · exact (h hlt_sq).elim
  rw [hmul_h] at hsq0
  have hchoose_ne : ((Nat.choose (idx_h.1 + idx_h.1 + 1) (idx_h.1 + 1) : ℕ) : F) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (by omega)
  exact b.ne_zero ⟨idx_h.1 + idx_h.1 + 1, hlt_sq⟩ ((smul_eq_zero.mp hsq0).resolve_left hchoose_ne)

/-- Over any characteristic-zero field `F`, `lowerSeries Z (n / 2 + 1)` is the unique abelian ideal
of maximal dimension `β(Z)` in any finite-dimensional null-filiform Zinbiel algebra `Z`. -/
theorem nullfiliform_unique_max_abelianIdeal_charZero {Z : ZinbielAlgebra F A}
    (hZ : IsPFiliform Z 0) :
    ∃! I : Submodule F A, IsIdeal Z I ∧ IsAbelian Z I ∧ Module.finrank F I = betaInv Z := by
  set n := Module.finrank F A
  obtain ⟨hid_half, hab_half, hdim_half⟩ := isAbelian_lowerSeries_half_add_one hZ
  have hbeta := nullfiliform_betaInv_charZero hZ
  refine ⟨lowerSeries Z (n / 2 + 1), ⟨hid_half, hab_half, hdim_half.trans hbeta.symm⟩, ?_⟩
  rintro I ⟨hI, habI, hdimI⟩
  rcases lt_or_ge n 2 with hn_small | hn2
  · rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · have hI0 : I = ⊥ := Submodule.finrank_eq_zero.mp (by have := Submodule.finrank_le I; omega)
      have hls0 : lowerSeries Z (n / 2 + 1) = ⊥ := Submodule.finrank_eq_zero.mp
        (by have := Submodule.finrank_le (lowerSeries Z (n / 2 + 1)); omega)
      exact hI0.trans hls0.symm
    · rw [show n / 2 + 1 = 1 by omega, lowerSeries_one]
      exact Submodule.eq_top_of_finrank_eq (by rw [hdimI, hbeta]; omega)
  · have hle : I ≤ lowerSeries Z (n / 2 + 1) := by
      by_contra hnot
      exact (nullfiliform_ideal_not_le_contains_lowerSeries_half hZ hn2 hI hnot).2 habI
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdimI, hdim_half, hbeta])

end NullFiliformCharZero

section NullFiliformComplex

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A]

/-- For an `n`-dimensional complex null-filiform Zinbiel algebra `Z`, `α(Z) = n - ⌊n / 2⌋`. -/
theorem nullfiliform_alphaInv {Z : ZinbielAlgebra ℂ A} (hZ : IsPFiliform Z 0) :
    alphaInv Z = Module.finrank ℂ A - Module.finrank ℂ A / 2 :=
  nullfiliform_alphaInv_charZero hZ

/-- For an `n`-dimensional complex null-filiform Zinbiel algebra `Z`, `β(Z) = n - ⌊n / 2⌋`. -/
theorem nullfiliform_betaInv {Z : ZinbielAlgebra ℂ A} (hZ : IsPFiliform Z 0) :
    betaInv Z = Module.finrank ℂ A - Module.finrank ℂ A / 2 :=
  nullfiliform_betaInv_charZero hZ

/-- Every `n`-dimensional complex null-filiform Zinbiel algebra `Z` has a unique abelian ideal of
maximal dimension `β(Z)`. -/
theorem nullfiliform_unique_max_abelianIdeal {Z : ZinbielAlgebra ℂ A} (hZ : IsPFiliform Z 0) :
    ∃! I : Submodule ℂ A, IsIdeal Z I ∧ IsAbelian Z I ∧ Module.finrank ℂ I = betaInv Z :=
  nullfiliform_unique_max_abelianIdeal_charZero hZ

/-- For an `n`-dimensional complex null-filiform Zinbiel algebra `Z`, `α(Z) = n - ⌊n / 2⌋`,
`β(Z) = n - ⌊n / 2⌋`, and there exists a unique abelian ideal of maximal dimension. -/
theorem nullfiliform {Z : ZinbielAlgebra ℂ A} (hZ : IsPFiliform Z 0) :
    alphaInv Z = Module.finrank ℂ A - Module.finrank ℂ A / 2 ∧
    betaInv Z = Module.finrank ℂ A - Module.finrank ℂ A / 2 ∧
    ∃! I : Submodule ℂ A, IsIdeal Z I ∧ IsAbelian Z I ∧ Module.finrank ℂ I = betaInv Z :=
  ⟨nullfiliform_alphaInv hZ, nullfiliform_betaInv hZ, nullfiliform_unique_max_abelianIdeal hZ⟩

end NullFiliformComplex

end Papers.arxiv_2202_03214
