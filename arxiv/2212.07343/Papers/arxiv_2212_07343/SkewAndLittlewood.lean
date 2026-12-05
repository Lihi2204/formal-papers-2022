module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seamus P. Albion, "Universal characters
   twisted by roots of unity", arXiv:2212.07343, https://arxiv.org/abs/2212.07343, DOI:
   https://doi.org/10.5802/alco.320. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07343.Defs

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Skew Schur and Littlewood-Type Factorizations (`arXiv:2212.07343v3`)

Formalizes the skew Schur factorization under $\varphi_t$, its sign commutation with $\omega$,
Littlewood's extra-variable factorizations via $\varphi_t^q$, the skew vanishing counterexample
$\varphi_2^q(s_{(4,4)/(1)}) = 0$, and Kumari's supersymmetric skew hook Schur factorization from
Seamus P. Albion, *Universal characters twisted by roots of unity*, `arXiv:2212.07343v3`
(Algebr. Comb. 6 (2023), no. 6, 1653–1676), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_07343.frobeniusSplit_of_stableSkewSchur`,
  `Papers.arxiv_2212_07343.frobeniusSplit_of_stableSchur_shapePartition`,
  `Papers.arxiv_2212_07343.aeval_twistedVars_skewSchurPoly`: Theorem 3.1
  and finite-variable root-of-unity specializations (`main.tex:700–713`, `1125–1162`).
- `Papers.arxiv_2212_07343.omega_frobeniusSplit_of_stableSkewSchur`: Proposition 3.5, skew
  Schur part (`\label{Prop_signs}`, `main.tex:843–846`, `1530–1533`).
- `Papers.arxiv_2212_07343.frobeniusSplitPoly_of_stableSchur_eq`,
  `Papers.arxiv_2212_07343.aeval_snoc_twistedVars_diagramSchurPoly_of_isRoot_cyclotomic`,
  `Papers.arxiv_2212_07343.aeval_snoc_twistedVars_diagramSchurPoly`: Proposition 6.2 and
  Theorem 6.1 (`\label{Thm_extra-y}`, `main.tex:1565–1645`).
- `Papers.arxiv_2212_07343.frobeniusSplitPoly_two_fourFour_div_one_eq_zero`: Section 6.1
  counterexample (`main.tex:1649–1667`).
- `Papers.arxiv_2212_07343.frobeniusSplitSupersym`,
  `Papers.arxiv_2212_07343.supersymAlgHom_frobeniusSplit_of_stableSkewSchur`,
  `Papers.arxiv_2212_07343.frobeniusSplitSupersym_hookSkewSchur`: Section 6.2 supersymmetric
  skew hook Schur factorization (`main.tex:1681–1702`).
-/

public section

namespace Papers.arxiv_2212_07343

open scoped BigOperators Finset YoungDiagram
open TauCeti TauCeti.SymmetricFunction CyclotomicTwist

private theorem sum_nbij_ne_zero {α β M : Type*} [AddCommMonoid M] {s : Finset α} {u : Finset β}
    {f : α → M} {g : β → M} (i : α → β) (hi : ∀ a ∈ s, i a ∈ u)
    (hinj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, i a₁ = i a₂ → a₁ = a₂)
    (hsurj : ∀ b ∈ u, g b ≠ 0 → ∃ a ∈ s, i a = b) (hfg : ∀ a ∈ s, f a = g (i a)) :
    ∑ a ∈ s, f a = ∑ b ∈ u, g b := by
  classical
  rw [(Finset.sum_congr rfl hfg).trans (Finset.sum_image hinj).symm]
  refine Finset.sum_subset (Finset.image_subset_iff.mpr hi) fun b hb hnot ↦ ?_
  by_contra hne; obtain ⟨a, ha, rfl⟩ := hsurj b hb hne
  exact hnot (Finset.mem_image_of_mem i ha)

/-! ### 1. Theorem 3.1: Skew Schur factorization under $\varphi_t$ -/

private theorem det_eq_zero_of_card_filter_gt {α : Type*} [CommRing α] {N : ℕ}
    (B : Matrix (Fin N) (Fin N) α) (rowTag colTag : Fin N → ℕ) {r₀ : ℕ}
    (hzero : ∀ i j : Fin N, rowTag i ≠ colTag j → B i j = 0)
    (hcard : (Finset.univ.filter fun j : Fin N ↦ colTag j = r₀).card <
      (Finset.univ.filter fun i : Fin N ↦ rowTag i = r₀).card) : B.det = 0 := by
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hex : ∃ i ∈ Finset.univ.filter (fun i : Fin N ↦ rowTag i = r₀),
      σ.symm i ∉ Finset.univ.filter (fun j : Fin N ↦ colTag j = r₀) := by
    by_contra! hall
    exact hcard.not_ge (Finset.card_le_card_of_injOn σ.symm (fun i hi ↦ hall i hi)
      fun _ _ _ _ h ↦ σ.symm.injective h)
  obtain ⟨i, hiR, hjC⟩ := hex
  rw [Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)), smul_zero]
  rw [Equiv.apply_symm_apply]
  exact hzero i (σ.symm i) fun h ↦ hjC (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hiR).2.symm.trans h).symm⟩)

private theorem block_idx_lt {N : ℕ} {m : ℕ → ℕ} {s : ℕ} (hs : ∑ u ∈ Finset.range s, m u ≤ N)
    {r : ℕ} (hr : r < s) {k : ℕ} (hk : k < m r) : (∑ u ∈ Finset.range r, m u) + k < N := by
  have hle := Finset.sum_le_sum_of_subset (f := m) (Finset.range_mono (Nat.succ_le_of_lt hr))
  rw [Finset.sum_range_succ] at hle; omega

private theorem det_prefix_eq_prod_blocks {α : Type*} [CommRing α] {N : ℕ}
    (B : Matrix (Fin N) (Fin N) α) (m : ℕ → ℕ)
    (hlower : ∀ (s a b : ℕ) (ha : a < N) (hb : b < N),
      (∑ u ∈ Finset.range s, m u) ≤ a → b < (∑ u ∈ Finset.range s, m u) → B ⟨a, ha⟩ ⟨b, hb⟩ = 0) :
    ∀ s (hs : ∑ u ∈ Finset.range s, m u ≤ N),
      (Matrix.of fun a b : Fin (∑ u ∈ Finset.range s, m u) ↦
        B ⟨a.1, a.2.trans_le hs⟩ ⟨b.1, b.2.trans_le hs⟩).det =
      ∏ r : Fin s, (Matrix.of fun k ℓ : Fin (m r.1) ↦
        B ⟨(∑ u ∈ Finset.range r.1, m u) + k.1, block_idx_lt hs r.2 k.2⟩
          ⟨(∑ u ∈ Finset.range r.1, m u) + ℓ.1, block_idx_lt hs r.2 ℓ.2⟩).det
  | 0, _ => by
    have : IsEmpty (Fin (∑ u ∈ Finset.range 0, m u)) := ⟨fun a ↦ by have := a.2; simp at this⟩
    rw [Matrix.det_isEmpty, Fintype.prod_empty]
  | s + 1, hs => by
    have hsum_eq : ∑ u ∈ Finset.range (s + 1), m u = (∑ u ∈ Finset.range s, m u) + m s :=
      Finset.sum_range_succ m s
    have hs' : ∑ u ∈ Finset.range s, m u ≤ N := by omega
    set off := ∑ u ∈ Finset.range s, m u
    let e := finSumFinEquiv.trans (finCongr hsum_eq.symm)
    let M_succ := Matrix.of fun a b : Fin (∑ u ∈ Finset.range (s + 1), m u) ↦
      B ⟨a.1, a.2.trans_le hs⟩ ⟨b.1, b.2.trans_le hs⟩
    let A := Matrix.of fun a b : Fin off ↦ B ⟨a.1, a.2.trans_le hs'⟩ ⟨b.1, b.2.trans_le hs'⟩
    let U := Matrix.of fun (a : Fin off) (b : Fin (m s)) ↦
      B ⟨a.1, a.2.trans_le hs'⟩ ⟨off + b.1, by omega⟩
    let D := Matrix.of fun a b : Fin (m s) ↦ B ⟨off + a.1, by omega⟩ ⟨off + b.1, by omega⟩
    have hsub : M_succ.submatrix e e = Matrix.fromBlocks A U 0 D := by
      ext (i | i) (j | j) <;>
        simp only [M_succ, A, U, D, e, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, Matrix.zero_apply, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
      exact hlower s (off + i.1) j.1 (by omega) (j.2.trans_le hs') (Nat.le_add_right off i.1) j.2
    rw [← Matrix.det_submatrix_equiv_self e M_succ, hsub, Matrix.det_fromBlocks_zero₂₁,
      det_prefix_eq_prod_blocks B m hlower s hs', Fin.prod_univ_castSucc]
    rfl

private theorem tCore_eq_of_runnerCount_eq {t : ℕ} (ht : 1 ≤ t) {lam mu : YoungDiagram} {n : ℕ}
    (hlam : lam.colLen 0 ≤ n * t) (hmu : mu.colLen 0 ≤ n * t)
    (hrc : ∀ r < t, lam.runnerCount t (n * t) r = mu.runnerCount t (n * t) r) :
    lam.macdonaldCore t = mu.macdonaldCore t := by
  have hcharge : lam.pAbacusCharge t ht = mu.pAbacusCharge t ht := funext fun s ↦ by
    let r : Fin t := (YoungDiagram.macdonaldIdxEquiv t).symm s
    have h1 := YoungDiagram.runnerCount_eq_toNat_macdonaldChargeShift ht lam n hlam r
    have h2 := YoungDiagram.runnerCount_eq_toNat_macdonaldChargeShift ht mu n hmu r
    have hto : (YoungDiagram.macdonaldChargeShift ht lam n r + 1).toNat =
        (YoungDiagram.macdonaldChargeShift ht mu n r + 1).toNat := by
      rw [← h1.1, ← h2.1, hrc r.1 r.2]
    have heq_mc : YoungDiagram.macdonaldChargeShift ht lam n r =
        YoungDiagram.macdonaldChargeShift ht mu n r := by
      have := h1.2.2; have := h2.2.2; omega
    rw [YoungDiagram.macdonaldChargeShift_def, YoungDiagram.macdonaldChargeShift_def,
      Equiv.apply_symm_apply] at heq_mc
    linarith
  have hrun : (fun r : Fin t ↦ (lam.macdonaldCore t).abacusRunner t r.1) =
      (fun r : Fin t ↦ (mu.macdonaldCore t).abacusRunner t r.1) := funext fun r ↦ by
    rw [YoungDiagram.abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht
        (YoungDiagram.isCore_macdonaldCore ht lam) r,
      YoungDiagram.abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht
        (YoungDiagram.isCore_macdonaldCore ht mu) r,
      YoungDiagram.pAbacusCharge_macdonaldCore ht lam,
      YoungDiagram.pAbacusCharge_macdonaldCore ht mu, hcharge]
  exact (YoungDiagram.shiftedBetaSet_inj.mp
    (by rw [← Abacus.interleaveRunners_abacusRunner ht (lam.macdonaldCore t),
      ← Abacus.interleaveRunners_abacusRunner ht (mu.macdonaldCore t), hrun])).2

private theorem rowLen_sub_eq_betaNumber_sub {N : ℕ} (lam mu : YoungDiagram) (a b : Fin N) :
    (lam.rowLen a : ℤ) - (a : ℤ) - ((mu.rowLen b : ℤ) - (b : ℤ)) =
      (lam.betaNumber N a : ℤ) - (mu.betaNumber N b : ℤ) := by
  have ha := lam.betaNumber_eq_intBetaNumber_add a.2
  have hb := mu.betaNumber_eq_intBetaNumber_add b.2
  rw [YoungDiagram.intBetaNumber_apply] at ha hb; linarith

private theorem not_natCast_dvd_sub_of_mod_ne {t x y : ℕ} (hmod : x % t ≠ y % t) :
    ¬ ((t : ℤ) ∣ (x : ℤ) - (y : ℤ)) := by
  rintro ⟨q, hq⟩
  have ht0 : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hq; omega
  have hxm : x % t < t := Nat.mod_lt x ht0
  have hym : y % t < t := Nat.mod_lt y ht0
  have hx' : (t : ℤ) * (x / t : ℤ) + (x % t : ℤ) = (x : ℤ) := by exact_mod_cast Nat.div_add_mod x t
  have hy' : (t : ℤ) * (y / t : ℤ) + (y % t : ℤ) = (y : ℤ) := by exact_mod_cast Nat.div_add_mod y t
  set k : ℤ := q - (x / t : ℤ) + (y / t : ℤ)
  have hrem : (x % t : ℤ) - (y % t : ℤ) = (t : ℤ) * k := by dsimp [k]; linarith
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have : (t : ℤ) * k ≤ -(t : ℤ) := by nlinarith
    omega
  · rw [hk, mul_zero] at hrem; exact hmod (by omega)
  · have : (t : ℤ) ≤ (t : ℤ) * k := by nlinarith
    omega

private theorem isRibbonTileable_bot_iff {t : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram) :
    lam.IsRibbonTileable t ⊥ ↔ lam.macdonaldCore t = ⊥ := by
  rw [YoungDiagram.isRibbonTileable_iff ht, YoungDiagram.macdonaldCore_bot]
  exact ⟨And.left, fun hc ↦ ⟨hc, fun r _ ↦ by rw [YoungDiagram.macdonaldQuot_bot]; exact bot_le⟩⟩

section SkewSchurFactorization
variable {R : Type*} [CommRing R]

/-- **Theorem 3.1 (`\label{Thm_skew}`, Farahat–Macdonald skew Schur factorization under
$\varphi_t$)**: $\varphi_t(s_{\lambda/\mu}) = 0$ unless $\lambda/\mu$ is $t$-ribbon tileable, in
which case $\varphi_t(s_{\lambda/\mu}) = \mathrm{sgn}_t(\lambda/\mu) \prod_{r = 0}^{t - 1}
s_{\lambda^{(r)} / \mu^{(r)}}$. -/
theorem frobeniusSplit_of_stableSkewSchur {t : ℕ} (ht : 1 ≤ t) (lam mu : YoungDiagram) :
    frobeniusSplit R t (DirectSum.of _ (lam.card - mu.card) (stableSkewSchur R mu lam)) =
      @ite _ (lam.IsRibbonTileable t mu) (Classical.propDecidable _)
        ((lam.ribbonSign t mu : ℤ) •
          ∏ r ∈ Finset.range t,
            (DirectSum.of _ ((lam.macdonaldQuot t r).card - (mu.macdonaldQuot t r).card)
              (stableSkewSchur R (mu.macdonaldQuot t r) (lam.macdonaldQuot t r)) :
              SymmetricFunction R))
        0 := by
  by_cases hle : mu ≤ lam
  · set n := lam.colLen 0
    set N := n * t
    have hlamN : lam.colLen 0 ≤ N := Nat.le_mul_of_pos_right n ht
    have hmuN : mu.colLen 0 ≤ N := (YoungDiagram.colLen_le_of_le hle 0).trans hlamN
    rw [of_stableSkewSchur_eq_det_hsymmZ mu lam hmuN hlamN, AlgHom.map_det]
    set M₀ : Matrix (Fin N) (Fin N) (SymmetricFunction R) :=
      (frobeniusSplit R t).mapMatrix (Matrix.of fun i j : Fin N ↦
        hsymmZ R ((lam.rowLen i : ℤ) - (i : ℤ) - ((mu.rowLen j : ℤ) - (j : ℤ))))
    set w_lam := lam.runnerSortPerm t N
    set w_mu := mu.runnerSortPerm t N
    set B : Matrix (Fin N) (Fin N) (SymmetricFunction R) := M₀.submatrix w_lam w_mu
    have hM₀_det : M₀.det = ((Equiv.Perm.sign w_lam * Equiv.Perm.sign w_mu : ℤˣ) : ℤ) • B.det := by
      have hperm : B.det =
          (((Equiv.Perm.sign w_mu * Equiv.Perm.sign w_lam : ℤˣ) : ℤ) : SymmetricFunction R) *
            M₀.det := by
        change ((M₀.submatrix w_lam id).submatrix id w_mu).det = _
        rw [Matrix.det_permute', Matrix.det_permute, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul]
      rw [zsmul_eq_mul, hperm, ← mul_assoc, ← Int.cast_mul, mul_comm (Equiv.Perm.sign w_mu),
        ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]
    have hB_entry (i j : Fin N) : B i j = frobeniusSplit R t
        (hsymmZ R ((lam.betaNumber N (w_lam i) : ℤ) - (mu.betaNumber N (w_mu j) : ℤ))) := by
      simp only [B, M₀, Matrix.submatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.of_apply, rowLen_sub_eq_betaNumber_sub lam mu (w_lam i) (w_mu j)]
    have hB_zero (i j : Fin N)
        (hmod : lam.betaNumber N (w_lam i) % t ≠ mu.betaNumber N (w_mu j) % t) : B i j = 0 := by
      rw [hB_entry, frobeniusSplit_hsymmZ ht, ite_eq_right (not_natCast_dvd_sub_of_mod_ne hmod)]
    by_cases hrc : ∀ r < t, lam.runnerCount t N r = mu.runnerCount t N r
    · have hcore : lam.macdonaldCore t = mu.macdonaldCore t :=
        tCore_eq_of_runnerCount_eq ht hlamN hmuN hrc
      have hoff_eq (s : ℕ) (hs : s ≤ t) :
          ∑ u ∈ Finset.range s, mu.runnerCount t N u =
            ∑ u ∈ Finset.range s, lam.runnerCount t N u :=
        Finset.sum_congr rfl fun u hu ↦ (hrc u ((Finset.mem_range.mp hu).trans_le hs)).symm
      have hlower : ∀ (s a b : ℕ) (ha : a < N) (hb : b < N),
          (∑ u ∈ Finset.range s, lam.runnerCount t N u) ≤ a →
          b < (∑ u ∈ Finset.range s, lam.runnerCount t N u) → B ⟨a, ha⟩ ⟨b, hb⟩ = 0 := by
        intro s a b ha hb ha_ge hb_lt
        refine hB_zero ⟨a, ha⟩ ⟨b, hb⟩ fun hmod_eq ↦ ?_
        set r := lam.betaNumber N (w_lam ⟨a, ha⟩) % t
        have hr_lt : r < t := Nat.mod_lt _ ht
        have ha_blk := (YoungDiagram.mem_block_iff_mod_eq t lam N r ⟨a, ha⟩).mp rfl
        have hb_blk := (YoungDiagram.mem_block_iff_mod_eq t mu N r ⟨b, hb⟩).mp hmod_eq.symm
        dsimp only at ha_blk hb_blk
        rw [hoff_eq r hr_lt.le, hoff_eq (r + 1) hr_lt] at hb_blk
        rcases lt_or_ge r s with hrs | hsr
        · have := Finset.sum_le_sum_of_subset (f := lam.runnerCount t N)
            (Finset.range_mono (show r + 1 ≤ s by omega)); omega
        · have := Finset.sum_le_sum_of_subset (f := lam.runnerCount t N)
            (Finset.range_mono hsr); omega
      have hsum_N : ∑ u ∈ Finset.range t, lam.runnerCount t N u = N :=
        YoungDiagram.sum_runnerCount ht lam N
      have hB_prod := det_prefix_eq_prod_blocks B (lam.runnerCount t N) hlower t hsum_N.le
      have hB_lhs : (Matrix.of fun a b : Fin (∑ u ∈ Finset.range t, lam.runnerCount t N u) ↦
          B ⟨a.1, a.2.trans_le hsum_N.le⟩ ⟨b.1, b.2.trans_le hsum_N.le⟩).det = B.det := by
        rw [← Matrix.det_submatrix_equiv_self (finCongr hsum_N) B]; rfl
      rw [hB_lhs] at hB_prod
      have hblock_det (r : Fin t) :
          (Matrix.of fun k ℓ : Fin (lam.runnerCount t N r.1) ↦
            B ⟨(∑ u ∈ Finset.range r.1, lam.runnerCount t N u) + k.1,
                block_idx_lt hsum_N.le r.2 k.2⟩
              ⟨(∑ u ∈ Finset.range r.1, lam.runnerCount t N u) + ℓ.1,
                block_idx_lt hsum_N.le r.2 ℓ.2⟩).det =
            DirectSum.of _ ((lam.macdonaldQuot t r.1).card - (mu.macdonaldQuot t r.1).card)
              (stableSkewSchur R (mu.macdonaldQuot t r.1) (lam.macdonaldQuot t r.1)) := by
        set mr := lam.runnerCount t N r.1
        have hcol_lam : (lam.macdonaldQuot t r.1).colLen 0 ≤ mr :=
          YoungDiagram.colLen_macdonaldQuot_le_runnerCount ht hlamN r.2
        have hcol_mu : (mu.macdonaldQuot t r.1).colLen 0 ≤ mr :=
          (YoungDiagram.colLen_macdonaldQuot_le_runnerCount ht hmuN r.2).trans_eq
            (hrc r.1 r.2).symm
        rw [of_stableSkewSchur_eq_det_hsymmZ _ _ hcol_mu hcol_lam]
        congr 1; ext k ℓ
        rw [Matrix.of_apply, Matrix.of_apply, hB_entry]
        have hβ_lam := YoungDiagram.betaNumber_runnerSortPerm_block_offset_eq ht hlamN r.2 k.2
        have hℓ_mu : ℓ.1 < mu.runnerCount t N r.1 := by rw [← hrc r.1 r.2]; exact ℓ.2
        have hβ_mu := YoungDiagram.betaNumber_runnerSortPerm_block_offset_eq ht hmuN r.2 hℓ_mu
        have hmu_lt : (∑ s ∈ Finset.range r.1, mu.runnerCount t N s) + ℓ.1 < N := by
          have := YoungDiagram.sum_runnerCount_le_of_lt ht mu N r.1 r.2
          rw [Finset.sum_range_succ] at this; omega
        have hfin_eq : (⟨(∑ s ∈ Finset.range r.1, lam.runnerCount t N s) + ℓ.1,
              block_idx_lt hsum_N.le r.2 ℓ.2⟩ : Fin N) =
            ⟨(∑ s ∈ Finset.range r.1, mu.runnerCount t N s) + ℓ.1, hmu_lt⟩ := by
          ext; dsimp; rw [hoff_eq r.1 r.2.le]
        rw [hfin_eq, hβ_lam, hβ_mu, ← hrc r.1 r.2]
        set q_lam := (lam.macdonaldQuot t r.1).betaNumber mr k
        set q_mu := (mu.macdonaldQuot t r.1).betaNumber mr ℓ
        have hdiff : ((t * q_lam + r.1 : ℕ) : ℤ) - ((t * q_mu + r.1 : ℕ) : ℤ) =
            (t : ℤ) * ((q_lam : ℤ) - (q_mu : ℤ)) := by push_cast; ring
        rw [hdiff, frobeniusSplit_hsymmZ ht, ite_eq_left (dvd_mul_right (t : ℤ) _),
          Int.mul_ediv_cancel_left _ (by omega),
          ← rowLen_sub_eq_betaNumber_sub (lam.macdonaldQuot t r.1) (mu.macdonaldQuot t r.1) k ℓ]
      rw [hM₀_det, hB_prod, Fintype.prod_congr _ _ hblock_det,
        Fin.prod_univ_eq_prod_range (fun r ↦ (DirectSum.of _
          ((lam.macdonaldQuot t r).card - (mu.macdonaldQuot t r).card)
          (stableSkewSchur R (mu.macdonaldQuot t r) (lam.macdonaldQuot t r)) :
          SymmetricFunction R)) t]
      by_cases hq_le : ∀ r < t, mu.macdonaldQuot t r ≤ lam.macdonaldQuot t r
      · have hrib : lam.IsRibbonTileable t mu :=
          (YoungDiagram.isRibbonTileable_iff ht).mpr ⟨hcore, hq_le⟩
        rw [ite_eq_left hrib, YoungDiagram.ribbonSign_eq_sign_mul_sign ht hrib hlamN]
      · rw [ite_eq_right fun h ↦ hq_le ((YoungDiagram.isRibbonTileable_iff ht).mp h).2]
        push Not at hq_le; obtain ⟨r₀, hr₀, hnot_le⟩ := hq_le
        rw [Finset.prod_eq_zero (Finset.mem_range.mpr hr₀)
          (of_stableSkewSchur_eq_zero_of_not_le hnot_le), smul_zero]
    · have hnrib : ¬ lam.IsRibbonTileable t mu := fun hrib ↦ hrc fun r hr ↦ by
        rw [← YoungDiagram.runnerCount_macdonaldCore ht hlamN hr,
          ((YoungDiagram.isRibbonTileable_iff ht).mp hrib).1,
          YoungDiagram.runnerCount_macdonaldCore ht hmuN hr]
      rw [ite_eq_right hnrib, hM₀_det]
      have hex_gt : ∃ r₀ ∈ Finset.range t, mu.runnerCount t N r₀ < lam.runnerCount t N r₀ := by
        by_contra! hall_le
        have hsum_eq : ∑ r ∈ Finset.range t, lam.runnerCount t N r =
            ∑ r ∈ Finset.range t, mu.runnerCount t N r := by
          rw [YoungDiagram.sum_runnerCount ht lam N, YoungDiagram.sum_runnerCount ht mu N]
        exact hrc fun r hr ↦ (Finset.sum_eq_sum_iff_of_le hall_le).mp hsum_eq r
          (Finset.mem_range.mpr hr)
      obtain ⟨r₀, _, hgt⟩ := hex_gt
      have hcard_tag (ν : YoungDiagram) :
          (Finset.univ.filter fun i : Fin N ↦
            ν.betaNumber N (ν.runnerSortPerm t N i) % t = r₀).card = ν.runnerCount t N r₀ := by
        rw [YoungDiagram.runnerCount_def]
        refine Finset.card_bij (fun i _ ↦ (ν.runnerSortPerm t N i : ℕ))
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ν.runnerSortPerm t N i).2,
            (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h ↦ (ν.runnerSortPerm t N).injective (Fin.ext h))
          (fun a ha ↦ ⟨(ν.runnerSortPerm t N).symm
              ⟨a, Finset.mem_range.mp (Finset.mem_filter.mp ha).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp ha).2⟩,
            by simp⟩)
      rw [det_eq_zero_of_card_filter_gt B (fun i ↦ lam.betaNumber N (w_lam i) % t)
        (fun j ↦ mu.betaNumber N (w_mu j) % t) hB_zero (by rwa [hcard_tag lam, hcard_tag mu]),
        smul_zero]
  · rw [of_stableSkewSchur_eq_zero_of_not_le hle, map_zero,
      ite_eq_right fun h ↦ hle (YoungDiagram.le_of_isRibbonTileable h)]

/-- Tileable branch of Theorem 3.1 (`frobeniusSplit_of_stableSkewSchur`). -/
theorem frobeniusSplit_of_stableSkewSchur_of_isRibbonTileable {t : ℕ} (ht : 1 ≤ t)
    {lam mu : YoungDiagram} (h : lam.IsRibbonTileable t mu) :
    frobeniusSplit R t (DirectSum.of _ (lam.card - mu.card) (stableSkewSchur R mu lam)) =
      (lam.ribbonSign t mu : ℤ) •
        ∏ r ∈ Finset.range t,
          (DirectSum.of _ ((lam.macdonaldQuot t r).card - (mu.macdonaldQuot t r).card)
            (stableSkewSchur R (mu.macdonaldQuot t r) (lam.macdonaldQuot t r)) :
            SymmetricFunction R) := by
  classical
  rw [frobeniusSplit_of_stableSkewSchur ht, ite_eq_left h]

/-- Non-tileable vanishing branch of Theorem 3.1 (`frobeniusSplit_of_stableSkewSchur`). -/
theorem frobeniusSplit_of_stableSkewSchur_of_not_isRibbonTileable {t : ℕ} (ht : 1 ≤ t)
    {lam mu : YoungDiagram} (h : ¬ lam.IsRibbonTileable t mu) :
    frobeniusSplit R t (DirectSum.of _ (lam.card - mu.card) (stableSkewSchur R mu lam)) = 0 := by
  classical
  rw [frobeniusSplit_of_stableSkewSchur ht, ite_eq_right h]

/-- **Littlewood's straight-shape Schur factorization under $\varphi_t$** (`main.tex:708–710`). -/
theorem frobeniusSplit_of_stableSchur_shapePartition {t : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram) :
    frobeniusSplit R t (DirectSum.of _ lam.card (stableSchur R (shapePartition lam))) =
      if lam.macdonaldCore t = ⊥ then
        (lam.ribbonSign t ⊥ : ℤ) •
          ∏ r ∈ Finset.range t,
            (DirectSum.of _ (lam.macdonaldQuot t r).card
              (stableSchur R (shapePartition (lam.macdonaldQuot t r))) : SymmetricFunction R)
      else 0 := by
  classical
  rw [← of_stableSkewSchur_bot, frobeniusSplit_of_stableSkewSchur ht]
  by_cases hc : lam.macdonaldCore t = ⊥
  · rw [ite_eq_left ((isRibbonTileable_bot_iff ht lam).mpr hc), ite_eq_left hc]
    congr 1; refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [YoungDiagram.macdonaldQuot_bot, of_stableSkewSchur_bot]
  · rw [ite_eq_right (mt (isRibbonTileable_bot_iff ht lam).mp hc), ite_eq_right hc]

end SkewSchurFactorization

section SkewSchurSpecialization
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- **Finite-variable root-of-unity specialization of Theorem 3.1 (cyclotomic form)**
(`main.tex:711–713`). -/
theorem aeval_twistedVars_skewSchurPoly_of_isRoot_cyclotomic {t : ℕ} (ht : 1 ≤ t) {ζ : S}
    (hζ : (Polynomial.cyclotomic t S).IsRoot ζ) {n : ℕ} (x : Fin n → S) (lam mu : YoungDiagram) :
    MvPolynomial.aeval (twistedVars t ζ x) (skewSchurPoly (n * t) R mu lam) =
      @ite _ (lam.IsRibbonTileable t mu) (Classical.propDecidable _)
        ((lam.ribbonSign t mu : ℤ) •
          ∏ r ∈ Finset.range t,
            MvPolynomial.aeval (fun i : Fin n ↦ x i ^ t)
              (skewSchurPoly n R (mu.macdonaldQuot t r) (lam.macdonaldQuot t r)))
        0 := by
  rw [← specialization_of_stableSkewSchur (n * t) mu lam,
    aeval_twistedVars_specialization_of_isRoot_cyclotomic ht hζ x,
    frobeniusSplit_of_stableSkewSchur ht]
  split_ifs with hrib
  · rw [map_zsmul, map_zsmul, map_prod, map_prod]
    congr 1; exact Finset.prod_congr rfl fun r _ ↦ by rw [specialization_of_stableSkewSchur]
  · rw [map_zero, map_zero]

/-- **Finite-variable root-of-unity specialization of Theorem 3.1** under `[NoZeroDivisors S]` and
`IsPrimitiveRoot ζ t` (`main.tex:711–713`). -/
theorem aeval_twistedVars_skewSchurPoly [NoZeroDivisors S] {t : ℕ} (ht : 1 ≤ t) {ζ : S}
    (hζ : IsPrimitiveRoot ζ t) {n : ℕ} (x : Fin n → S) (lam mu : YoungDiagram) :
    MvPolynomial.aeval (twistedVars t ζ x) (skewSchurPoly (n * t) R mu lam) =
      @ite _ (lam.IsRibbonTileable t mu) (Classical.propDecidable _)
        ((lam.ribbonSign t mu : ℤ) •
          ∏ r ∈ Finset.range t,
            MvPolynomial.aeval (fun i : Fin n ↦ x i ^ t)
              (skewSchurPoly n R (mu.macdonaldQuot t r) (lam.macdonaldQuot t r)))
        0 := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  · let : IsDomain S := NoZeroDivisors.to_isDomain S
    exact aeval_twistedVars_skewSchurPoly_of_isRoot_cyclotomic ht (hζ.isRoot_cyclotomic ht) x lam mu

/-- **Littlewood's root-of-unity specialization for straight Schur polynomials** (cyclotomic form,
`main.tex:711–713`). -/
theorem aeval_twistedVars_diagramSchurPoly_of_isRoot_cyclotomic {t : ℕ} (ht : 1 ≤ t) {ζ : S}
    (hζ : (Polynomial.cyclotomic t S).IsRoot ζ) {n : ℕ} (x : Fin n → S) (lam : YoungDiagram) :
    MvPolynomial.aeval (twistedVars t ζ x) (diagramSchurPoly (n * t) R lam) =
      if lam.macdonaldCore t = ⊥ then
        (lam.ribbonSign t ⊥ : ℤ) •
          ∏ r ∈ Finset.range t,
            MvPolynomial.aeval (fun i : Fin n ↦ x i ^ t)
              (diagramSchurPoly n R (lam.macdonaldQuot t r))
      else 0 := by
  classical
  rw [← skewSchurPoly_bot (n := n * t) (R := R) (outer := lam),
    aeval_twistedVars_skewSchurPoly_of_isRoot_cyclotomic ht hζ x lam ⊥]
  by_cases hc : lam.macdonaldCore t = ⊥
  · rw [ite_eq_left ((isRibbonTileable_bot_iff ht lam).mpr hc), ite_eq_left hc]
    congr 1; refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [YoungDiagram.macdonaldQuot_bot, skewSchurPoly_bot]
  · rw [ite_eq_right (mt (isRibbonTileable_bot_iff ht lam).mp hc), ite_eq_right hc]

/-- **Littlewood's root-of-unity specialization for straight Schur polynomials** under
`[NoZeroDivisors S]` and `IsPrimitiveRoot ζ t` (`main.tex:711–713`). -/
theorem aeval_twistedVars_diagramSchurPoly [NoZeroDivisors S] {t : ℕ} (ht : 1 ≤ t) {ζ : S}
    (hζ : IsPrimitiveRoot ζ t) {n : ℕ} (x : Fin n → S) (lam : YoungDiagram) :
    MvPolynomial.aeval (twistedVars t ζ x) (diagramSchurPoly (n * t) R lam) =
      if lam.macdonaldCore t = ⊥ then
        (lam.ribbonSign t ⊥ : ℤ) •
          ∏ r ∈ Finset.range t,
            MvPolynomial.aeval (fun i : Fin n ↦ x i ^ t)
              (diagramSchurPoly n R (lam.macdonaldQuot t r))
      else 0 := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  · let : IsDomain S := NoZeroDivisors.to_isDomain S
    exact aeval_twistedVars_diagramSchurPoly_of_isRoot_cyclotomic ht
      (hζ.isRoot_cyclotomic ht) x lam

end SkewSchurSpecialization

/-! ### 2. Proposition 3.5 (skew Schur case): Commutation of $\omega$ and $\varphi_t$ up to sign -/

section OmegaCommutation
variable {R : Type*} [CommRing R]

/-- **Proposition 3.5 (`\label{Prop_signs}`, skew Schur case, `main.tex:843–846`)**:
$\omega(\varphi_t(s_{\lambda/\mu})) = (-1)^{(t - 1) \sum_{r = 0}^{t - 1}
(|\lambda^{(r)}| - |\mu^{(r)}|)}\, \varphi_t(\omega(s_{\lambda/\mu}))$. -/
theorem omega_frobeniusSplit_of_stableSkewSchur {t : ℕ} (ht : 1 ≤ t) (lam mu : YoungDiagram) :
    omega R (frobeniusSplit R t
      (DirectSum.of _ (lam.card - mu.card) (stableSkewSchur R mu lam))) =
      (-1 : R) ^ ((t - 1) * ∑ r ∈ Finset.range t,
        ((lam.macdonaldQuot t r).card - (mu.macdonaldQuot t r).card)) •
        frobeniusSplit R t
          (omega R (DirectSum.of _ (lam.card - mu.card) (stableSkewSchur R mu lam))) := by
  classical
  rw [omega_of_stableSkewSchur, frobeniusSplit_of_stableSkewSchur ht lam mu,
    frobeniusSplit_of_stableSkewSchur ht lam.transpose mu.transpose]
  by_cases hrib : lam.IsRibbonTileable t mu
  · rw [ite_eq_left hrib, ite_eq_left (YoungDiagram.isRibbonTileable_transpose_iff.mpr hrib),
      map_zsmul, map_prod]
    have hprod_eq :
        (∏ r ∈ Finset.range t, omega R (DirectSum.of _
          ((lam.macdonaldQuot t r).card - (mu.macdonaldQuot t r).card)
          (stableSkewSchur R (mu.macdonaldQuot t r) (lam.macdonaldQuot t r)))) =
        ∏ r ∈ Finset.range t, (DirectSum.of _
          ((lam.transpose.macdonaldQuot t r).card - (mu.transpose.macdonaldQuot t r).card)
          (stableSkewSchur R (mu.transpose.macdonaldQuot t r)
            (lam.transpose.macdonaldQuot t r)) : SymmetricFunction R) := by
      rw [← Finset.prod_range_reflect]
      exact Finset.prod_congr rfl fun r hr ↦ by
        rw [omega_of_stableSkewSchur,
          ← YoungDiagram.macdonaldQuot_transpose ht lam (Finset.mem_range.mp hr),
          ← YoungDiagram.macdonaldQuot_transpose ht mu (Finset.mem_range.mp hr)]
    rw [hprod_eq]
    obtain ⟨hcore, hq_le⟩ := (YoungDiagram.isRibbonTileable_iff ht).mp hrib
    have hdiv : (lam.card - mu.card) / t =
        ∑ r ∈ Finset.range t, ((lam.macdonaldQuot t r).card - (mu.macdonaldQuot t r).card) := by
      have hsum_sub : ∑ r ∈ Finset.range t,
          ((lam.macdonaldQuot t r).card - (mu.macdonaldQuot t r).card) =
          (∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card) -
            ∑ r ∈ Finset.range t, (mu.macdonaldQuot t r).card :=
        eq_tsub_of_add_eq ((Finset.sum_add_distrib.symm).trans
          (Finset.sum_congr rfl fun r hr ↦ Nat.sub_add_cancel
            (Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr
              (hq_le r (Finset.mem_range.mp hr))))))
      rw [YoungDiagram.card_eq_card_macdonaldCore_add_mul_sum_macdonaldQuot ht lam,
        YoungDiagram.card_eq_card_macdonaldCore_add_mul_sum_macdonaldQuot ht mu, hcore,
        Nat.add_sub_add_left, ← Nat.mul_sub_left_distrib, ← hsum_sub, Nat.mul_div_right _ ht]
    have hsign_u : lam.ribbonSign t mu =
        (-1 : ℤˣ) ^ ((t - 1) * ∑ r ∈ Finset.range t,
          ((lam.macdonaldQuot t r).card - (mu.macdonaldQuot t r).card)) *
          lam.transpose.ribbonSign t mu.transpose := by
      rw [← hdiv, ← YoungDiagram.ribbonSign_mul_transpose ht hrib, mul_assoc,
        Int.units_mul_self, mul_one]
    set P : SymmetricFunction R := ∏ r ∈ Finset.range t,
      DirectSum.of _
        ((lam.transpose.macdonaldQuot t r).card - (mu.transpose.macdonaldQuot t r).card)
        (stableSkewSchur R (mu.transpose.macdonaldQuot t r) (lam.transpose.macdonaldQuot t r))
    rw [← Int.cast_smul_eq_zsmul R (lam.ribbonSign t mu : ℤ) P,
      ← Int.cast_smul_eq_zsmul R (lam.transpose.ribbonSign t mu.transpose : ℤ) P,
      smul_smul, hsign_u]
    congr 1
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  · rw [ite_eq_right hrib, ite_eq_right (mt YoungDiagram.isRibbonTileable_transpose_iff.mp hrib),
      map_zero, smul_zero]

end OmegaCommutation

/-! ### 3. Proposition 6.2 and Theorem 6.1: Extra-variable Littlewood factorizations -/

private theorem eq_horizontal_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) :
    μ = YoungDiagram.horizontal (μ.rowLen 0) :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by
    rcases i with _ | i
    · exact (YoungDiagram.rowLen_horizontal_zero _).symm
    · rw [YoungDiagram.rowLen_horizontal_succ]
      exact μ.rowLen_eq_zero_of_colLen_le (h.trans (Nat.le_add_left 1 i)))

/-- For $t \ge 1$, `lam.macdonaldCore t` is a single-row diagram `(c)` with $c < t$ iff
`(lam.macdonaldCore t).colLen 0 ≤ 1`. -/
theorem tCore_eq_horizontal_iff_colLen_le_one {t : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram) :
    (∃ c < t, lam.macdonaldCore t = YoungDiagram.horizontal c) ↔
      (lam.macdonaldCore t).colLen 0 ≤ 1 := by
  refine ⟨fun ⟨c, _, hc⟩ ↦ by rw [hc, YoungDiagram.colLen_horizontal]; split_ifs <;> omega,
    fun hcol ↦ ?_⟩
  have heq := eq_horizontal_of_colLen_le_one hcol
  refine ⟨(lam.macdonaldCore t).rowLen 0, by_contra fun hge ↦ ?_, heq⟩
  have hcore := YoungDiagram.isCore_macdonaldCore ht lam; rw [heq] at hcore
  exact YoungDiagram.not_isCore_horizontal ht (Nat.not_lt.mp hge) hcore

private theorem isRimHook_horizontal_add_and_height {m t : ℕ} (ht : 1 ≤ t) :
    (YoungDiagram.horizontal (m + t)).IsRimHook (YoungDiagram.horizontal m) ∧
      (YoungDiagram.horizontal (m + t)).rimHookHeight (YoungDiagram.horizontal m) = 0 := by
  have hx : (0, m) ∈ YoungDiagram.horizontal (m + t) :=
    YoungDiagram.mem_horizontal.mpr ⟨rfl, by omega⟩
  have hrem : (YoungDiagram.horizontal (m + t)).removeRimHook (0, m) = YoungDiagram.horizontal m :=
    YoungDiagram.rowLen_injective (funext fun i ↦ by
      rw [YoungDiagram.rowLen_removeRimHook hx, YoungDiagram.removeRimHookRowLen_def,
        YoungDiagram.colLen_horizontal_of_lt (by omega : m < m + t)]
      rcases i with _ | i <;> simp)
  refine ⟨hrem ▸ YoungDiagram.isRimHook_removeRimHook hx, ?_⟩
  rw [← hrem, YoungDiagram.rimHookHeight_removeRimHook hx, YoungDiagram.legLength_def,
    YoungDiagram.colLen_horizontal_of_lt (by omega : m < m + t)]
  rfl

private def horizontalRibbonDecomp {t : ℕ} (ht : 1 ≤ t) (c : ℕ) :
    ∀ ℓ : ℕ, { D : YoungDiagram.RibbonDecomposition t
        (YoungDiagram.horizontal (ℓ * t + c)) (YoungDiagram.horizontal c) // D.totalHeight = 0 }
  | 0 =>
    ⟨{ length := 0
       seq := fun _ ↦ YoungDiagram.horizontal c
       seq_zero := rfl
       seq_last := by simp
       step_isRimHook := fun i ↦ Fin.elim0 i
       step_card := fun i ↦ Fin.elim0 i },
     by simp [YoungDiagram.RibbonDecomposition.totalHeight_def]⟩
  | ℓ + 1 =>
    let ⟨D, hD⟩ := horizontalRibbonDecomp ht c ℓ
    have hEq : (ℓ + 1) * t + c = (ℓ * t + c) + t := by ring
    have hstep := isRimHook_horizontal_add_and_height (m := ℓ * t + c) ht
    ⟨D.snoc (hEq ▸ hstep.1) (by simp [hEq]), by
      rw [YoungDiagram.RibbonDecomposition.totalHeight_snoc, hD, zero_add]
      exact hEq ▸ hstep.2⟩

private theorem tCore_horizontal_mul_add {t : ℕ} (ht : 1 ≤ t) (ℓ : ℕ) {c : ℕ} (hc : c < t) :
    (YoungDiagram.horizontal (ℓ * t + c)).macdonaldCore t = YoungDiagram.horizontal c := by
  have hrib : (YoungDiagram.horizontal (ℓ * t + c)).IsRibbonTileable t
      (YoungDiagram.horizontal c) := ⟨(horizontalRibbonDecomp ht c ℓ).1⟩
  rw [((YoungDiagram.isRibbonTileable_iff ht).mp hrib).1,
    YoungDiagram.macdonaldCore_of_isCore (YoungDiagram.isCore_horizontal hc)]

private theorem abacusRunner_horizontal_mul_add {t : ℕ} (ht : 1 ≤ t) (ℓ : ℕ) {c : ℕ}
    (hc : c < t) {a : ℕ} (ha : a < t) (q : ℤ) :
    q ∈ (YoungDiagram.horizontal (ℓ * t + c)).abacusRunner t a ↔
      (a = c ∧ q = (ℓ : ℤ)) ∨ q ≤ -1 := by
  have htZ : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have hcZ : (c : ℤ) < t := by exact_mod_cast hc
  have haZ : (a : ℤ) < t := by exact_mod_cast ha
  have hc0 : (0 : ℤ) ≤ c := Int.natCast_nonneg c
  have ha0 : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  rw [YoungDiagram.mem_abacusRunner_iff]
  constructor
  · rintro ⟨_ | j, hi⟩
    · rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_horizontal_zero] at hi
      push_cast at hi
      have hsub : (t : ℤ) * ((ℓ : ℤ) - q) = (a : ℤ) - (c : ℤ) := by linarith
      have hdvd : (t : ℤ) ∣ (a : ℤ) - (c : ℤ) := ⟨(ℓ : ℤ) - q, hsub.symm⟩
      rcases lt_trichotomy (a : ℤ) (c : ℤ) with h | h | h
      · obtain ⟨k, hk⟩ := hdvd
        have : k ≤ -1 := by
          by_contra hk0
          have : 0 ≤ (t : ℤ) * k := mul_nonneg (by omega) (by omega)
          omega
        have : (t : ℤ) * k ≤ -(t : ℤ) := by nlinarith
        omega
      · have hq : q = (ℓ : ℤ) := by nlinarith
        exact Or.inl ⟨by omega, hq⟩
      · obtain ⟨k, hk⟩ := hdvd
        have : 1 ≤ k := by
          by_contra hk0
          have : (t : ℤ) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
          omega
        have : (t : ℤ) ≤ (t : ℤ) * k := by nlinarith
        omega
    · rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_horizontal_succ] at hi
      push_cast at hi
      have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg j
      exact Or.inr (by nlinarith)
  · rintro (⟨rfl, rfl⟩ | hq)
    · refine ⟨0, ?_⟩
      rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_horizontal_zero]
      push_cast; ring
    · have hneg : (t : ℤ) * q + (a : ℤ) ≤ -1 := by nlinarith
      refine ⟨(-((t : ℤ) * q + (a : ℤ)) - 1).toNat + 1, ?_⟩
      rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_horizontal_succ]
      omega

private theorem macdonaldQuot_horizontal_mul_add {t : ℕ} (ht : 1 ≤ t) (ℓ : ℕ) {c : ℕ}
    (hc : c < t) {r : ℕ} (hr : r < t) :
    (YoungDiagram.horizontal (ℓ * t + c)).macdonaldQuot t r =
      if r = (c + t - 1) % t then YoungDiagram.horizontal ℓ else ⊥ := by
  set μ := YoungDiagram.horizontal (ℓ * t + c)
  set s : Fin t := YoungDiagram.macdonaldIdxEquiv t ⟨r, hr⟩
  have hiff : r = (c + t - 1) % t ↔ s.1 = c := by
    change (⟨r, hr⟩ : Fin t).1 = ((YoungDiagram.macdonaldIdxEquiv t).symm ⟨c, hc⟩).1 ↔ s.1 = c
    rw [← Fin.ext_iff, Equiv.eq_symm_apply, Fin.ext_iff]
  rw [show μ.macdonaldQuot t r = μ.macdonaldQuotient t ⟨r, hr⟩ from
      YoungDiagram.macdonaldQuot_val t μ ⟨r, hr⟩,
    YoungDiagram.macdonaldQuotient_def, if_congr hiff rfl rfl]
  have hrun := YoungDiagram.abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv t ht μ s
  by_cases hsc : s.1 = c
  · rw [ite_eq_left hsc]
    have hset : μ.abacusRunner t s.1 = (YoungDiagram.horizontal ℓ).shiftedBetaSet 0 := by
      ext q
      rw [abacusRunner_horizontal_mul_add ht ℓ hc s.2, YoungDiagram.mem_shiftedBetaSet_iff]
      simp only [hsc, true_and, add_zero]
      exact ⟨fun h ↦ h.elim (fun hq ↦ ⟨0, by simp [YoungDiagram.intBetaNumber_apply, hq]⟩)
          fun hq ↦ ⟨(-q - 1).toNat + 1, by
            rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_horizontal_succ]; omega⟩,
        fun ⟨i, hi⟩ ↦ by
          rcases i with _ | j <;> simp [YoungDiagram.intBetaNumber_apply] at hi <;> omega⟩
    exact (YoungDiagram.shiftedBetaSet_inj.mp (hrun.symm.trans hset)).2
  · rw [ite_eq_right hsc]
    have hset : μ.abacusRunner t s.1 = (⊥ : YoungDiagram).shiftedBetaSet (-1) := by
      ext q; rw [abacusRunner_horizontal_mul_add ht ℓ hc s.2, YoungDiagram.shiftedBetaSet_bot]
      simp [hsc]
    exact (YoungDiagram.shiftedBetaSet_inj.mp (hrun.symm.trans hset)).2

private theorem ribbonSign_horizontal_mul_add {t : ℕ} (ht : 1 ≤ t) {lam : YoungDiagram} (ℓ : ℕ)
    {c : ℕ} (hc : c < t)
    (hrib : lam.IsRibbonTileable t (YoungDiagram.horizontal (ℓ * t + c))) :
    lam.ribbonSign t (YoungDiagram.horizontal (ℓ * t + c)) =
      lam.ribbonSign t (YoungDiagram.horizontal c) := by
  set N := max (lam.colLen 0) 1
  have hN_lam : lam.colLen 0 ≤ N := le_max_left _ _
  have hN_hor : (YoungDiagram.horizontal (ℓ * t + c)).colLen 0 ≤ N :=
    (by rw [YoungDiagram.colLen_horizontal]; split_ifs <;> omega : _ ≤ 1).trans (le_max_right _ _)
  have hrib_c : lam.IsRibbonTileable t (YoungDiagram.horizontal c) := by
    rw [YoungDiagram.isRibbonTileable_iff ht]
    have hcore := ((YoungDiagram.isRibbonTileable_iff ht).mp hrib).1
    rw [tCore_horizontal_mul_add ht ℓ hc] at hcore
    exact ⟨hcore.trans
        (YoungDiagram.macdonaldCore_of_isCore (YoungDiagram.isCore_horizontal hc)).symm,
      fun r _ ↦ by
        rw [YoungDiagram.macdonaldQuot_of_isCore (YoungDiagram.isCore_horizontal hc)]; exact bot_le⟩
  obtain ⟨D, hD⟩ := horizontalRibbonDecomp ht c ℓ
  have hsign_hor := YoungDiagram.sign_runnerSortPerm_eq_neg_one_pow_totalHeight_mul ht D hN_hor
  rw [hD, pow_zero, one_mul] at hsign_hor
  rw [YoungDiagram.ribbonSign_eq_sign_mul_sign ht hrib hN_lam, hsign_hor,
    ← YoungDiagram.ribbonSign_eq_sign_mul_sign ht hrib_c hN_lam]

section LittlewoodExtraVar
variable {R : Type*} [CommRing R]

/-- **Proposition 6.2 (`main.tex:1600–1645`, Littlewood factorization under $\varphi_t^q$)**:
$\varphi_t^q(s_\lambda) = 0$ unless $\mathrm{core}_t(\lambda) = (c)$ with $0 \le c < t$
(equivalently `(lam.macdonaldCore t).colLen 0 ≤ 1`), in which case, for
$c = (\mathrm{core}_t(\lambda))_0$
and $r_0 = (c + t - 1) \bmod t$, $\varphi_t^q(s_\lambda) = \mathrm{sgn}_t(\lambda / (c))\, q^c
\bigl(\prod_{r \ne r_0} s_{\lambda^{(r)}}\bigr) \sum_{\ell = 0}^{\lambda^{(r_0)}_0} q^{\ell t}
s_{\lambda^{(r_0)} / (\ell)}$. -/
theorem frobeniusSplitPoly_of_stableSchur_eq {t : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram) :
    frobeniusSplitPoly R t (DirectSum.of _ lam.card (stableSchur R (shapePartition lam))) =
      if (lam.macdonaldCore t).colLen 0 ≤ 1 then
        let c := (lam.macdonaldCore t).rowLen 0
        let r₀ := (c + t - 1) % t
        ((lam.ribbonSign t (YoungDiagram.horizontal c) : ℤ) : Polynomial (SymmetricFunction R)) *
          Polynomial.X ^ c *
          Polynomial.C (∏ r ∈ (Finset.range t).erase r₀,
            (DirectSum.of _ (lam.macdonaldQuot t r).card
              (stableSchur R (shapePartition (lam.macdonaldQuot t r))) : SymmetricFunction R)) *
          ∑ ℓ ∈ Finset.range ((lam.macdonaldQuot t r₀).rowLen 0 + 1),
            Polynomial.X ^ (ℓ * t) *
              Polynomial.C (DirectSum.of _
                ((lam.macdonaldQuot t r₀).card - (YoungDiagram.horizontal ℓ).card)
                (stableSkewSchur R (YoungDiagram.horizontal ℓ) (lam.macdonaldQuot t r₀)))
      else 0 := by
  rw [frobeniusSplitPoly_of_stableSchur_shapePartition]
  by_cases hcol : (lam.macdonaldCore t).colLen 0 ≤ 1
  · rw [ite_eq_left hcol]; dsimp only
    set c := (lam.macdonaldCore t).rowLen 0
    set r₀ := (c + t - 1) % t
    obtain ⟨c', hc'_lt, hc'_eq⟩ := (tCore_eq_horizontal_iff_colLen_le_one ht lam).mpr hcol
    have hc_eq : c = c' := by change (lam.macdonaldCore t).rowLen 0 = c'; rw [hc'_eq]; simp
    have hc_lt : c < t := hc_eq ▸ hc'_lt
    have hcore_c : lam.macdonaldCore t = YoungDiagram.horizontal c := hc_eq ▸ hc'_eq
    have hr₀_lt : r₀ < t := Nat.mod_lt _ ht
    have hrib_of_lt {ℓ : ℕ} (hℓ : ℓ < (lam.macdonaldQuot t r₀).rowLen 0 + 1) :
        lam.IsRibbonTileable t (YoungDiagram.horizontal (ℓ * t + c)) := by
      rw [YoungDiagram.isRibbonTileable_iff ht, tCore_horizontal_mul_add ht ℓ hc_lt]
      refine ⟨hcore_c, fun r hr ↦ ?_⟩
      rw [macdonaldQuot_horizontal_mul_add ht ℓ hc_lt hr]
      split_ifs with hr0
      · change r = r₀ at hr0; subst hr0
        intro ⟨i, j⟩ hij
        obtain ⟨rfl, hj⟩ := YoungDiagram.mem_horizontal.mp hij
        exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      · exact bot_le
    rw [Finset.mul_sum]; symm
    refine sum_nbij_ne_zero (fun ℓ ↦ ℓ * t + c) ?_ ?_ ?_ ?_
    · intro ℓ hℓ
      have hle := YoungDiagram.rowLen_le_of_le
        (YoungDiagram.le_of_isRibbonTileable (hrib_of_lt (Finset.mem_range.mp hℓ))) 0
      rw [YoungDiagram.rowLen_horizontal_zero] at hle
      exact Finset.mem_range.mpr (by omega)
    · intro ℓ₁ _ ℓ₂ _ heq
      exact Nat.eq_of_mul_eq_mul_right ht (Nat.add_right_cancel heq)
    · intro k _ hne
      have hrib : lam.IsRibbonTileable t (YoungDiagram.horizontal k) := by
        by_contra hnrib
        exact hne (by
          rw [frobeniusSplit_of_stableSkewSchur_of_not_isRibbonTileable ht hnrib,
            map_zero, zero_mul])
      have hk_div : k = (k / t) * t + k % t := by have := Nat.div_add_mod k t; linarith
      obtain ⟨hc_k, hq_k⟩ := (YoungDiagram.isRibbonTileable_iff ht).mp hrib
      rw [hk_div, tCore_horizontal_mul_add ht (k / t) (Nat.mod_lt k ht), hcore_c] at hc_k
      have hmod_eq : k % t = c := by
        simpa using (congrArg (fun ν : YoungDiagram ↦ ν.rowLen 0) hc_k).symm
      have hq_r0 := hq_k r₀ hr₀_lt
      rw [hk_div, hmod_eq, macdonaldQuot_horizontal_mul_add ht (k / t) hc_lt hr₀_lt,
        ite_eq_left rfl] at hq_r0
      have hℓ_le := YoungDiagram.rowLen_le_of_le hq_r0 0
      rw [YoungDiagram.rowLen_horizontal_zero] at hℓ_le
      exact ⟨k / t, Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ_le), by rw [← hmod_eq, ← hk_div]⟩
    · intro ℓ hℓ
      have hrib := hrib_of_lt (Finset.mem_range.mp hℓ)
      rw [frobeniusSplit_of_stableSkewSchur_of_isRibbonTileable ht hrib,
        ribbonSign_horizontal_mul_add ht ℓ hc_lt hrib,
        ← Finset.mul_prod_erase (Finset.range t) _ (Finset.mem_range.mpr hr₀_lt),
        macdonaldQuot_horizontal_mul_add ht ℓ hc_lt hr₀_lt, ite_eq_left rfl]
      have herase :
          (∏ r ∈ (Finset.range t).erase r₀,
            (DirectSum.of _
              ((lam.macdonaldQuot t r).card -
                ((YoungDiagram.horizontal (ℓ * t + c)).macdonaldQuot t r).card)
              (stableSkewSchur R ((YoungDiagram.horizontal (ℓ * t + c)).macdonaldQuot t r)
                (lam.macdonaldQuot t r)) : SymmetricFunction R)) =
          ∏ r ∈ (Finset.range t).erase r₀,
            DirectSum.of _ (lam.macdonaldQuot t r).card
              (stableSchur R (shapePartition (lam.macdonaldQuot t r))) :=
        Finset.prod_congr rfl fun r hr ↦ by
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hr
          rw [macdonaldQuot_horizontal_mul_add ht ℓ hc_lt (Finset.mem_range.mp hmem),
            ite_eq_right hne, of_stableSkewSchur_bot]
      rw [herase, ← Int.cast_smul_eq_zsmul (SymmetricFunction R), smul_eq_mul,
        Polynomial.C_mul, Polynomial.C_mul, map_intCast, pow_add]
      ring
  · rw [ite_eq_right hcol]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hnrib : ¬ lam.IsRibbonTileable t (YoungDiagram.horizontal k) := fun hrib ↦ by
      have hc_eq := ((YoungDiagram.isRibbonTileable_iff ht).mp hrib).1
      have hk_div : k = (k / t) * t + k % t := by have := Nat.div_add_mod k t; linarith
      rw [hk_div, tCore_horizontal_mul_add ht (k / t) (Nat.mod_lt k ht)] at hc_eq
      exact hcol (by rw [hc_eq, YoungDiagram.colLen_horizontal]; split_ifs <;> omega)
    rw [frobeniusSplit_of_stableSkewSchur_of_not_isRibbonTileable ht hnrib, map_zero, zero_mul]

end LittlewoodExtraVar

section LittlewoodExtraVarSpecialization
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

private theorem specialization_of_stableSchur_shapePartition (d : ℕ) (μ : YoungDiagram) :
    specialization R d (DirectSum.of _ μ.card (stableSchur R (shapePartition μ))) =
      diagramSchurPoly d R μ := by
  rw [specialization_of, coe_stableSymmetricProj_stableSchur, schurPoly_fin_shapePartition]

private theorem aeval_snoc_diagramSchurPoly_eq_sum (n : ℕ) (u : Fin n → S) (y : S)
    (μ : YoungDiagram) :
    MvPolynomial.aeval (Fin.snoc u y) (diagramSchurPoly (n + 1) R μ) =
      ∑ ℓ ∈ Finset.range (μ.rowLen 0 + 1),
        y ^ ℓ * MvPolynomial.aeval u (skewSchurPoly n R (YoungDiagram.horizontal ℓ) μ) := by
  have hroot : (Polynomial.cyclotomic 1 S).IsRoot (1 : S) := by
    simp [Polynomial.IsRoot.def, Polynomial.cyclotomic_one]
  let f : SymmetricFunction R := DirectSum.of _ μ.card (stableSchur R (shapePartition μ))
  have hspec := aeval_snoc_twistedVars_specialization_of_isRoot_cyclotomic
    (R := R) (S := S) (t := 1) le_rfl hroot u y f
  have hcast : ∀ d (hd : d = n + 1) (v : Fin d → S),
      (∀ k : Fin d, v k = Fin.snoc (α := fun _ ↦ S) u y (Fin.cast hd k)) →
      MvPolynomial.aeval v (specialization R d f) =
        MvPolynomial.aeval (Fin.snoc u y) (specialization R (n + 1) f) := by
    rintro _ rfl v hv
    exact congrArg (fun w ↦ MvPolynomial.aeval w (specialization R (n + 1) f)) (funext hv)
  have hlhs : MvPolynomial.aeval (Fin.snoc (twistedVars 1 (1 : S) u) y)
      (specialization R (n * 1 + 1) f) =
      MvPolynomial.aeval (Fin.snoc u y) (diagramSchurPoly (n + 1) R μ) := by
    rw [hcast (n * 1 + 1) (by rw [mul_one]) _ fun k ↦ by
        refine Fin.lastCases (by simp) (fun i ↦ ?_) k
        have hi : (Fin.cast (by rw [mul_one]) i.castSucc : Fin (n + 1)) =
            (Fin.cast (mul_one n) i).castSucc := rfl
        rw [Fin.snoc_castSucc, hi, Fin.snoc_castSucc, twistedVars_def,
          Fin.val_eq_zero (finProdFinEquiv.symm i).2, pow_zero, one_mul]
        exact congrArg u (Fin.ext (by simp [finProdFinEquiv])),
      specialization_of_stableSchur_shapePartition]
  rw [← hlhs, hspec, frobeniusSplitPoly_of_stableSchur_shapePartition,
    ← Polynomial.coe_eval₂RingHom, map_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Polynomial.coe_eval₂RingHom, frobeniusSplit_one, AlgHom.id_apply, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X_pow, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, specialization_of_stableSkewSchur,
    mul_comm]
  exact congrArg (y ^ ℓ * ·) (congrArg (MvPolynomial.aeval · _) (funext fun i ↦ pow_one (u i)))

/-- **Theorem 6.1 (`\label{Thm_extra-y}`, Littlewood extra-variable Schur factorization,
cyclotomic form, `main.tex:1565–1577`)**: over any commutative $R$-algebra $S$ and root $\zeta$ of
$\Phi_t(X)$, $s_\lambda(X, \zeta X, \dots, \zeta^{t-1} X, q)$ vanishes unless
`(lam.macdonaldCore t).colLen 0 ≤ 1`, in which case it factors as
$\mathrm{sgn}_t(\lambda / (c))\, q^c\, s_{\lambda^{(r_0)}}(X^t, q^t) \prod_{r \ne r_0}
s_{\lambda^{(r)}}(X^t)$ with $c = (\mathrm{core}_t(\lambda))_0$ and $r_0 = (c + t - 1) \bmod t$.
Holds unconditionally for all `lam : YoungDiagram` since both sides vanish if
$n t + 1 < \ell(\lambda)$. -/
theorem aeval_snoc_twistedVars_diagramSchurPoly_of_isRoot_cyclotomic {t : ℕ} (ht : 1 ≤ t)
    {ζ : S} (hζ : (Polynomial.cyclotomic t S).IsRoot ζ) {n : ℕ} (x : Fin n → S) (q : S)
    (lam : YoungDiagram) :
    MvPolynomial.aeval (Fin.snoc (twistedVars t ζ x) q) (diagramSchurPoly (n * t + 1) R lam) =
      if (lam.macdonaldCore t).colLen 0 ≤ 1 then
        let c := (lam.macdonaldCore t).rowLen 0
        let r₀ := (c + t - 1) % t
        ((lam.ribbonSign t (YoungDiagram.horizontal c) : ℤ) : S) *
          q ^ c *
          MvPolynomial.aeval (Fin.snoc (fun i ↦ x i ^ t) (q ^ t))
            (diagramSchurPoly (n + 1) R (lam.macdonaldQuot t r₀)) *
          ∏ r ∈ (Finset.range t).erase r₀,
            MvPolynomial.aeval (fun i ↦ x i ^ t)
              (diagramSchurPoly n R (lam.macdonaldQuot t r))
      else 0 := by
  rw [← specialization_of_stableSchur_shapePartition (n * t + 1) lam,
    aeval_snoc_twistedVars_specialization_of_isRoot_cyclotomic ht hζ x q,
    frobeniusSplitPoly_of_stableSchur_eq ht lam]
  split_ifs with hcol
  · dsimp only
    set c := (lam.macdonaldCore t).rowLen 0
    set r₀ := (c + t - 1) % t
    set ev := Polynomial.eval₂RingHom
      ((MvPolynomial.aeval fun i : Fin n ↦ x i ^ t).toRingHom.comp
        (specialization R n).toRingHom) q
    change ev _ = _
    rw [map_mul, map_mul, map_mul, map_intCast, map_pow, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.eval₂_C, ← Polynomial.coe_eval₂RingHom, map_sum]
    have hprod :
        ((MvPolynomial.aeval fun i : Fin n ↦ x i ^ t).toRingHom.comp
          (specialization R n).toRingHom)
          (∏ r ∈ (Finset.range t).erase r₀,
            (DirectSum.of _ (lam.macdonaldQuot t r).card
              (stableSchur R (shapePartition (lam.macdonaldQuot t r))) : SymmetricFunction R)) =
        ∏ r ∈ (Finset.range t).erase r₀,
          MvPolynomial.aeval (fun i ↦ x i ^ t)
            (diagramSchurPoly n R (lam.macdonaldQuot t r)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, specialization_of_stableSchur_shapePartition]
    have hsum :
        (∑ ℓ ∈ Finset.range ((lam.macdonaldQuot t r₀).rowLen 0 + 1),
          ev (Polynomial.X ^ (ℓ * t) *
            Polynomial.C (DirectSum.of _
              ((lam.macdonaldQuot t r₀).card - (YoungDiagram.horizontal ℓ).card)
              (stableSkewSchur R (YoungDiagram.horizontal ℓ) (lam.macdonaldQuot t r₀))))) =
        MvPolynomial.aeval (Fin.snoc (fun i ↦ x i ^ t) (q ^ t))
          (diagramSchurPoly (n + 1) R (lam.macdonaldQuot t r₀)) := by
      rw [aeval_snoc_diagramSchurPoly_eq_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, specialization_of_stableSkewSchur,
        mul_comm ℓ t, pow_mul]
    rw [hprod, hsum]; ring
  · rw [Polynomial.eval₂_zero]

/-- **Theorem 6.1 (`\label{Thm_extra-y}`, Littlewood extra-variable Schur factorization)** under
`[NoZeroDivisors S]` and `IsPrimitiveRoot ζ t` (`main.tex:1565–1577`). -/
theorem aeval_snoc_twistedVars_diagramSchurPoly [NoZeroDivisors S] {t : ℕ} (ht : 1 ≤ t) {ζ : S}
    (hζ : IsPrimitiveRoot ζ t) {n : ℕ} (x : Fin n → S) (q : S) (lam : YoungDiagram) :
    MvPolynomial.aeval (Fin.snoc (twistedVars t ζ x) q) (diagramSchurPoly (n * t + 1) R lam) =
      if (lam.macdonaldCore t).colLen 0 ≤ 1 then
        let c := (lam.macdonaldCore t).rowLen 0
        let r₀ := (c + t - 1) % t
        ((lam.ribbonSign t (YoungDiagram.horizontal c) : ℤ) : S) *
          q ^ c *
          MvPolynomial.aeval (Fin.snoc (fun i ↦ x i ^ t) (q ^ t))
            (diagramSchurPoly (n + 1) R (lam.macdonaldQuot t r₀)) *
          ∏ r ∈ (Finset.range t).erase r₀,
            MvPolynomial.aeval (fun i ↦ x i ^ t)
              (diagramSchurPoly n R (lam.macdonaldQuot t r))
      else 0 := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  · let : IsDomain S := NoZeroDivisors.to_isDomain S
    exact aeval_snoc_twistedVars_diagramSchurPoly_of_isRoot_cyclotomic ht
      (hζ.isRoot_cyclotomic ht) x q lam

end LittlewoodExtraVarSpecialization

/-! ### 4. Section 6.1: Skew horizontal-strip vanishing and the $(4, 4) / (1)$ counterexample -/

section SkewCounterexample
variable {R : Type*} [CommRing R]

/-- Necessary condition for nonvanishing of $\varphi_t^q(s_{\lambda/\mu})$ (`main.tex:1657–1658`):
if no horizontal-strip extension $\nu \succ \mu$ makes $\lambda/\nu$ $t$-ribbon tileable, then
$\varphi_t^q(s_{\lambda/\mu}) = 0$. -/
theorem frobeniusSplitPoly_of_stableSkewSchur_eq_zero_of_forall_not_isRibbonTileable
    {t : ℕ} (ht : 1 ≤ t) {lam mu : YoungDiagram}
    (h : ∀ ν : YoungDiagram, mu ≤ ν → ν.InterlacedBy mu → ¬ lam.IsRibbonTileable t ν) :
    frobeniusSplitPoly R t
      (DirectSum.of _ (lam.card - mu.card) (stableSkewSchur R mu lam)) = 0 := by
  rw [frobeniusSplitPoly_of_stableSkewSchur]
  refine Finset.sum_eq_zero fun ν hν ↦ ?_
  obtain ⟨_, hle, hint⟩ := Finset.mem_filter.mp hν
  rw [frobeniusSplit_of_stableSkewSchur_of_not_isRibbonTileable ht (h ν hle hint),
    map_zero, zero_mul]

/-- **Section 6.1 counterexample (`main.tex:1660–1667`)**: for $\lambda = (4, 4)$ and $\mu = (1)$
at $t = 2$, $\nu = (2)$ satisfies $\mu \le \nu$, $\nu \succ \mu$, and $\lambda / \nu$ is $2$-ribbon
tileable, yet $\varphi_2^q(s_{(4, 4) / (1)}) = 0$ over every commutative ring `R`. -/
theorem frobeniusSplitPoly_two_fourFour_div_one_eq_zero :
    let lam := YoungDiagram.ofRowLensFin (fun _ : Fin 2 ↦ 4) antitone_const
    let mu := YoungDiagram.horizontal 1
    (∃ ν : YoungDiagram, mu ≤ ν ∧ ν.InterlacedBy mu ∧ lam.IsRibbonTileable 2 ν) ∧
      frobeniusSplitPoly R 2
        (DirectSum.of _ (lam.card - mu.card) (stableSkewSchur R mu lam)) = 0 := by
  intro lam mu
  refine ⟨⟨YoungDiagram.horizontal 2, ?_, ?_, ?_⟩, ?_⟩
  · intro ⟨i, j⟩ hij
    obtain ⟨rfl, hj⟩ := YoungDiagram.mem_horizontal.mp hij
    exact YoungDiagram.mem_horizontal.mpr ⟨rfl, by omega⟩
  · refine YoungDiagram.interlacedBy_iff.mpr fun i ↦ ?_
    dsimp only [mu]; rcases i with _ | i <;> simp
  · let mid := YoungDiagram.ofRowLensFin ![4, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
    have hstep1 := (isRimHook_horizontal_add_and_height (m := 2) (t := 2) (by decide)).1
    have hx_mid : (1, 0) ∈ mid := (YoungDiagram.mem_ofRowLensFin_iff _ _).mpr ⟨by decide, by decide⟩
    have hcol_mid : mid.colLen 0 = 2 := by rw [YoungDiagram.colLen_ofRowLensFin]; decide
    have hmid0 : mid.rowLen 0 = 4 := YoungDiagram.rowLen_ofRowLensFin _ _ (0 : Fin 2)
    have hmid1 : mid.rowLen 1 = 2 := YoungDiagram.rowLen_ofRowLensFin _ _ (1 : Fin 2)
    have hrem_mid : mid.removeRimHook (1, 0) = YoungDiagram.horizontal 4 :=
      YoungDiagram.rowLen_injective (funext fun i ↦ by
        rw [YoungDiagram.rowLen_removeRimHook hx_mid, YoungDiagram.removeRimHookRowLen_def,
          hcol_mid]
        rcases i with _ | _ | i
        · simp [hmid0]
        · simp
        · simp [mid, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le])
    have hx_lam : (1, 2) ∈ lam := (YoungDiagram.mem_ofRowLensFin_iff _ _).mpr ⟨by decide, by decide⟩
    have hcol_lam : lam.colLen 2 = 2 := by rw [YoungDiagram.colLen_ofRowLensFin]; decide
    have hlam0 : lam.rowLen 0 = 4 := YoungDiagram.rowLen_ofRowLensFin _ _ (0 : Fin 2)
    have hrem_lam : lam.removeRimHook (1, 2) = mid :=
      YoungDiagram.rowLen_injective (funext fun i ↦ by
        rw [YoungDiagram.rowLen_removeRimHook hx_lam, YoungDiagram.removeRimHookRowLen_def,
          hcol_lam]
        rcases i with _ | _ | i
        · simp [hlam0, hmid0]
        · simp [hmid1]
        · simp [lam, mid, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le])
    have hc_mid : mid.card = 6 := by rw [YoungDiagram.card_ofRowLensFin]; decide
    have hc_lam : lam.card = 8 := by rw [YoungDiagram.card_ofRowLensFin]; decide
    let D1 := (YoungDiagram.RibbonDecomposition.refl 2 (YoungDiagram.horizontal 2)).snoc
      hstep1 (by simp)
    let D2 := D1.snoc (hrem_mid ▸ YoungDiagram.isRimHook_removeRimHook hx_mid)
      (by rw [hc_mid, YoungDiagram.card_horizontal])
    exact ⟨D2.snoc (hrem_lam ▸ YoungDiagram.isRimHook_removeRimHook hx_lam)
      (by rw [hc_lam, hc_mid])⟩
  · have hcol_mu : mu.colLen 0 ≤ 2 := by
      dsimp [mu]; rw [YoungDiagram.colLen_horizontal]; split_ifs <;> omega
    have hcol_lam : lam.colLen 0 ≤ 2 := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
    rw [of_stableSkewSchur_eq_det_hsymmZ mu lam hcol_mu hcol_lam, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one]
    rw [show lam.rowLen 0 = 4 from YoungDiagram.rowLen_ofRowLensFin _ _ (0 : Fin 2),
      show lam.rowLen 1 = 4 from YoungDiagram.rowLen_ofRowLensFin _ _ (1 : Fin 2),
      show mu.rowLen 0 = 1 from YoungDiagram.rowLen_horizontal_zero 1,
      show mu.rowLen 1 = 0 from YoungDiagram.rowLen_horizontal_succ 1 0]
    norm_num
    rw [hsymmZ_of_nonneg (by decide : (0 : ℤ) ≤ 3), hsymmZ_of_nonneg (by decide : (0 : ℤ) ≤ 4),
      hsymmZ_of_nonneg (by decide : (0 : ℤ) ≤ 5), hsymmZ_of_nonneg (by decide : (0 : ℤ) ≤ 2)]
    have hp2 := frobeniusSplitPoly_of_stableHsymm_mul_add (R := R) (t := 2) (by decide) 1
      (b := 0) (by decide)
    have hp3 := frobeniusSplitPoly_of_stableHsymm_mul_add (R := R) (t := 2) (by decide) 1
      (b := 1) (by decide)
    have hp4 := frobeniusSplitPoly_of_stableHsymm_mul_add (R := R) (t := 2) (by decide) 2
      (b := 0) (by decide)
    have hp5 := frobeniusSplitPoly_of_stableHsymm_mul_add (R := R) (t := 2) (by decide) 2
      (b := 1) (by decide)
    change frobeniusSplitPoly R 2 (DirectSum.of _ (1 * 2 + 1) (stableHsymm R (1 * 2 + 1))) *
        frobeniusSplitPoly R 2 (DirectSum.of _ (2 * 2 + 0) (stableHsymm R (2 * 2 + 0))) -
      frobeniusSplitPoly R 2 (DirectSum.of _ (2 * 2 + 1) (stableHsymm R (2 * 2 + 1))) *
        frobeniusSplitPoly R 2 (DirectSum.of _ (1 * 2 + 0) (stableHsymm R (1 * 2 + 0))) = 0
    rw [hp2, hp3, hp4, hp5]; ring

end SkewCounterexample

/-! ### 5. Section 6.2: Supersymmetric skew hook Schur factorizations -/

section SupersymmetricFactorization
variable (R : Type*) [CommRing R]

/-- **Bi-alphabet supersymmetric $t$-Frobenius splitting endomorphism** on
$\Lambda_R \otimes_R \Lambda_R$, acting as `frobeniusSplit R t` on $X$ and as
$\omega \circ \varphi_t \circ \omega$ on $Y$ (sending $e_r(Y) \mapsto e_{r/t}(Y)$ when $t \mid r$
and $0$ otherwise). -/
noncomputable def frobeniusSplitSupersym (t : ℕ) : BiSym R →ₐ[R] BiSym R :=
  Algebra.TensorProduct.map (frobeniusSplit R t)
    (((omega R).toAlgHom.comp (frobeniusSplit R t)).comp (omega R).toAlgHom)

/-- Definitional expansion of `frobeniusSplitSupersym`. -/
theorem frobeniusSplitSupersym_def (t : ℕ) :
    frobeniusSplitSupersym R t =
      Algebra.TensorProduct.map (frobeniusSplit R t)
        (((omega R).toAlgHom.comp (frobeniusSplit R t)).comp (omega R).toAlgHom) := (rfl)

variable {R}

@[simp, grind =]
theorem frobeniusSplitSupersym_tmul (t : ℕ) (f g : SymmetricFunction R) :
    frobeniusSplitSupersym R t (f ⊗ₜ[R] g) =
      frobeniusSplit R t f ⊗ₜ[R] omega R (frobeniusSplit R t (omega R g)) := by
  rw [frobeniusSplitSupersym_def, Algebra.TensorProduct.map_tmul]; rfl

@[simp, grind =]
theorem frobeniusSplitSupersym_inlX (t : ℕ) (f : SymmetricFunction R) :
    frobeniusSplitSupersym R t (inlX R f) = inlX R (frobeniusSplit R t f) := by
  rw [inlX_apply, frobeniusSplitSupersym_tmul, map_one, map_one, map_one, ← inlX_apply]

@[simp, grind =]
theorem frobeniusSplitSupersym_inrY (t : ℕ) (g : SymmetricFunction R) :
    frobeniusSplitSupersym R t (inrY R g) = inrY R (omega R (frobeniusSplit R t (omega R g))) := by
  rw [inrY_apply, frobeniusSplitSupersym_tmul, map_one, ← inrY_apply]

/-- `frobeniusSplitSupersym R t` intertwines `supersymAlgHom R` with `frobeniusSplit R t`. -/
theorem frobeniusSplitSupersym_comp_supersymAlgHom (t : ℕ) :
    (frobeniusSplitSupersym R t).comp (supersymAlgHom R) =
      (supersymAlgHom R).comp (frobeniusSplit R t) := by
  refine algHom_ext_hsymm fun r ↦ ?_
  set n := r + 1
  rw [AlgHom.comp_apply, AlgHom.comp_apply, ← hsymmZ_natCast n, ← supersymHsymmZ_def,
    supersymHsymmZ_natCast, map_sum, hsymmZ_natCast, frobeniusSplit_of_stableHsymm]
  by_cases hdvd : t ∣ n
  · obtain ⟨q, hq⟩ := hdvd
    have ht0 : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp [n] at hq
    have hdiv : n / t = q := by rw [hq, Nat.mul_div_right q ht0]
    rw [ite_eq_left ⟨q, hq⟩, hdiv, ← hsymmZ_natCast q, ← supersymHsymmZ_def,
      supersymHsymmZ_natCast]; symm
    refine sum_nbij_ne_zero (fun k ↦ t * k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk ⊢
      have : t * k ≤ t * q := Nat.mul_le_mul_left t (by omega)
      omega
    · intro k₁ _ k₂ _ heq; exact Nat.eq_of_mul_eq_mul_left ht0 heq
    · intro j hj hne; rw [Finset.mem_range] at hj
      have hdj : t ∣ j := by
        by_contra hnd
        exact hne (by
          rw [map_mul, frobeniusSplitSupersym_inlX, frobeniusSplit_of_stableHsymm,
            ite_eq_right hnd, map_zero, zero_mul])
      obtain ⟨k, rfl⟩ := hdj
      have hkq : k ≤ q := by
        by_contra hgt
        have hlt : t * q < t * k := Nat.mul_lt_mul_of_pos_left (by omega) ht0
        omega
      exact ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    · intro k hk; rw [Finset.mem_range] at hk
      have hsub : n - t * k = t * (q - k) := by
        have : t * (q - k) + t * k = t * q := by rw [← mul_add, Nat.sub_add_cancel (by omega)]
        omega
      rw [map_mul, frobeniusSplitSupersym_inlX, frobeniusSplitSupersym_inrY,
        omega_of_stableEsymm, hsub, frobeniusSplit_of_stableHsymm, frobeniusSplit_of_stableHsymm,
        ite_eq_left (dvd_mul_right t k), ite_eq_left (dvd_mul_right t (q - k)),
        Nat.mul_div_right k ht0, Nat.mul_div_right (q - k) ht0, omega_of_stableHsymm]
  · rw [ite_eq_right hdvd, map_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [inlX_mul_inrY, frobeniusSplitSupersym_tmul, omega_of_stableEsymm]
    by_cases hdj : t ∣ j
    · have hnd : ¬ t ∣ n - j := fun h2 ↦ hdvd (by
        have hsum : j + (n - j) = n := Nat.add_sub_of_le (by omega)
        rw [← hsum]; exact dvd_add hdj h2)
      rw [frobeniusSplit_of_stableHsymm t (n - j), ite_eq_right hnd, map_zero (omega R),
        TensorProduct.tmul_zero]
    · rw [frobeniusSplit_of_stableHsymm t j, ite_eq_right hdj, TensorProduct.zero_tmul]

/-- Pointwise intertwining of `frobeniusSplitSupersym` and `supersymAlgHom`. -/
@[simp, grind =]
theorem frobeniusSplitSupersym_supersymAlgHom (t : ℕ) (f : SymmetricFunction R) :
    frobeniusSplitSupersym R t (supersymAlgHom R f) = supersymAlgHom R (frobeniusSplit R t f) :=
  DFunLike.congr_fun (frobeniusSplitSupersym_comp_supersymAlgHom t) f

/-- Action of `frobeniusSplitSupersym R t` on $h_m[X - \varepsilon Y]$ ($t \ge 1$). -/
@[simp, grind =]
theorem frobeniusSplitSupersym_supersymHsymmZ {t : ℕ} (ht : 1 ≤ t) (m : ℤ) :
    frobeniusSplitSupersym R t (supersymHsymmZ R m) =
      if (t : ℤ) ∣ m then supersymHsymmZ R (m / (t : ℤ)) else 0 := by
  rw [supersymHsymmZ_def, frobeniusSplitSupersym_supersymAlgHom, frobeniusSplit_hsymmZ ht]
  split_ifs with hdvd
  · rw [← supersymHsymmZ_def]
  · rw [map_zero]

/-- **Kumari's supersymmetric skew hook Schur factorization via plethystic substitution**
(`main.tex:1696–1702`, \cite[Theorem 3.2]{Kumari22}). -/
theorem supersymAlgHom_frobeniusSplit_of_stableSkewSchur {t : ℕ} (ht : 1 ≤ t)
    (lam mu : YoungDiagram) :
    supersymAlgHom R (frobeniusSplit R t
      (DirectSum.of _ (lam.card - mu.card) (stableSkewSchur R mu lam))) =
      @ite _ (lam.IsRibbonTileable t mu) (Classical.propDecidable _)
        ((lam.ribbonSign t mu : ℤ) •
          ∏ r ∈ Finset.range t, hookSkewSchur R (lam.macdonaldQuot t r) (mu.macdonaldQuot t r))
        0 := by
  rw [frobeniusSplit_of_stableSkewSchur ht]
  split_ifs with hrib
  · rw [map_zsmul, map_prod]
    congr 1; exact Finset.prod_congr rfl fun r _ ↦ by rw [← hookSkewSchur_def]
  · rw [map_zero]

/-- **Kumari's supersymmetric skew hook Schur factorization** (`main.tex:1681–1702`,
\cite[Theorem 3.2]{Kumari22}). -/
theorem frobeniusSplitSupersym_hookSkewSchur {t : ℕ} (ht : 1 ≤ t) (lam mu : YoungDiagram) :
    frobeniusSplitSupersym R t (hookSkewSchur R lam mu) =
      @ite _ (lam.IsRibbonTileable t mu) (Classical.propDecidable _)
        ((lam.ribbonSign t mu : ℤ) •
          ∏ r ∈ Finset.range t, hookSkewSchur R (lam.macdonaldQuot t r) (mu.macdonaldQuot t r))
        0 := by
  rw [hookSkewSchur_def, frobeniusSplitSupersym_supersymAlgHom,
    supersymAlgHom_frobeniusSplit_of_stableSkewSchur ht]

end SupersymmetricFactorization

end Papers.arxiv_2212_07343
