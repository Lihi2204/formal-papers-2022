module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Ponniah, "Compress-Forward Schemes
   for General Networks", arXiv:2209.10017 (v1), https://arxiv.org/abs/2209.10017. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10017.Defs

/-!
# Information-Theoretic Identities and Telescoping for Layerings

This module develops the conditional entropy identities for `layerCondEntropy`, including
congruence, boundary vanishing, the three-set conditional chain-rule identity (Claim 4.1),
conditioning monotonicity, the general nested-prefix telescoping identity, and full-set agreement
between the layering and composite rate bounds at $S = \mathcal{S}(d)$.

## Main declarations

- `Papers.arxiv_2209_10017.layerCondEntropy_congr_idx`,
  `Papers.arxiv_2209_10017.layerCondEntropy_congr`,
  `Papers.arxiv_2209_10017.layerCondEntropy_eq_zero_of_empty`,
  `Papers.arxiv_2209_10017.layerCondEntropy_activeSet_eq_zero_of_lt`,
  `Papers.arxiv_2209_10017.layerCondEntropy_activeSet_eq_zero_of_gt`,
  `Papers.arxiv_2209_10017.layerCondEntropy_activeSet_empty`: congruence and boundary properties
  of $h[B_l \mid \tilde{B}_l]$.
- `Papers.arxiv_2209_10017.layerCondEntropy_claim1`: three-set conditional chain-rule
  identity
  $h[S_1 \mid S_2] + h[S_3 \mid S_2 \setminus S_3] = h[S_1 \cup S_3 \mid S_2 \setminus S_3]$.
- `Papers.arxiv_2209_10017.layerCondEntropy_mono_cond`: monotonicity of
  $h[B_l \mid \tilde{B}_l]$ under shrinking conditioning subsets.
- `Papers.arxiv_2209_10017.sum_layerCondEntropy_telescope`,
  `Papers.arxiv_2209_10017.sum_layerCondEntropy_full`,
  `Papers.arxiv_2209_10017.layerRateBound_full_eq_compositeRateBound`: general nested-prefix
  telescoping identity and full-set agreement at $S = \mathcal{S}(d)$.

## Source correspondence

In `arXiv:2209.10017`:
- `induction.tex:37-44` (`\label{claim1}`): `layerCondEntropy_claim1`.
- `induction.tex:287`, `lemma7.tex:116`, `160-162` (`\label{newgrandefinale10}`):
  `layerCondEntropy_mono_cond`, `sum_layerCondEntropy_telescope`.
- `compressforward.tex:615-626`: `sum_layerCondEntropy_full`,
  `layerRateBound_full_eq_compositeRateBound`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2209_10017

open InformationTheory

/-! ### Properties, Claim 4.1, monotonicity, and telescoping of `layerCondEntropy` -/

section LayerCondEntropyProps

variable {d : ℕ} {X Y Yhat : Fin d → Type*}

/-- Congruence of `layerCondEntropy` when active and conditioning subsets agree at shifted
layer indices `(l₁, l₁ - 1)` and `(l₂, l₂ - 1)`. -/
theorem layerCondEntropy_congr_idx [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (Yhat i)] (hd : 3 ≤ d)
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    {B₁ B₂ Btilde₁ Btilde₂ : ℤ → Finset (Fin d)} {l₁ l₂ : ℤ}
    (hB_l : B₁ l₁ = B₂ l₂) (hB_lm1 : B₁ (l₁ - 1) = B₂ (l₂ - 1))
    (hBt_l : Btilde₁ l₁ = Btilde₂ l₂) (hBt_lm1 : Btilde₁ (l₁ - 1) = Btilde₂ (l₂ - 1)) :
    layerCondEntropy hd P B₁ Btilde₁ l₁ = layerCondEntropy hd P B₂ Btilde₂ l₂ := by
  rw [layerCondEntropy_def, layerCondEntropy_def]
  let eL := (piFinsetCongr (α := X) hB_l).prodCongr (yhatSubCongr (Yhat := Yhat) hB_lm1)
  let eR := (piFinsetCongr (α := X) hBt_l).prodCongr
    ((yhatSubCongr (Yhat := Yhat) hBt_lm1).prodCongr (Equiv.refl (Y (destNode d hd))))
  have h1 := condEntropyRVBits_equiv_left P eL
    (fun ω ↦ (xSubRV (B₁ l₁) ω, yhatSubRV (B₁ (l₁ - 1)) ω))
    (fun ω ↦ (xSubRV (B₂ l₂) ω, yhatSubRV (B₂ (l₂ - 1)) ω))
    (fun ω ↦ Prod.ext (by ext i; simp [eL]) (by ext i; simp [eL]))
    (fun ω ↦ (xSubRV (Btilde₁ l₁) ω, yhatSubRV (Btilde₁ (l₁ - 1)) ω, yDestRV hd ω))
  have h2 := condEntropyRVBits_equiv_right P eR
    (fun ω ↦ (xSubRV (B₂ l₂) ω, yhatSubRV (B₂ (l₂ - 1)) ω))
    (fun ω ↦ (xSubRV (Btilde₁ l₁) ω, yhatSubRV (Btilde₁ (l₁ - 1)) ω, yDestRV hd ω))
    (fun ω ↦ (xSubRV (Btilde₂ l₂) ω, yhatSubRV (Btilde₂ (l₂ - 1)) ω, yDestRV hd ω))
    (fun ω ↦ Prod.ext (by ext i; simp [eR]) (Prod.ext (by ext i; simp [eR]) rfl))
  exact h1.trans h2

/-- Congruence of `layerCondEntropy` when active and conditioning subsets agree at `l` and
`l - 1`. -/
theorem layerCondEntropy_congr [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    (hd : 3 ≤ d)
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    {B₁ B₂ Btilde₁ Btilde₂ : ℤ → Finset (Fin d)} {l : ℤ}
    (hB_l : B₁ l = B₂ l) (hB_lm1 : B₁ (l - 1) = B₂ (l - 1))
    (hBt_l : Btilde₁ l = Btilde₂ l) (hBt_lm1 : Btilde₁ (l - 1) = Btilde₂ (l - 1)) :
    layerCondEntropy hd P B₁ Btilde₁ l = layerCondEntropy hd P B₂ Btilde₂ l :=
  layerCondEntropy_congr_idx hd P hB_l hB_lm1 hBt_l hBt_lm1

/-- `layerCondEntropy` vanishes when both `B l` and `B (l - 1)` are empty. -/
theorem layerCondEntropy_eq_zero_of_empty [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (Yhat i)] (hd : 3 ≤ d)
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (B Btilde : ℤ → Finset (Fin d)) (l : ℤ)
    (hBl : B l = ∅) (hBlm1 : B (l - 1) = ∅) :
    layerCondEntropy hd P B Btilde l = 0 := by
  rw [layerCondEntropy_def]
  have _ : Subsingleton (∀ i : ↥(B l), X i.1) :=
    ⟨fun f g ↦ funext fun i ↦ False.elim (by rw [hBl] at i; exact Finset.notMem_empty _ i.2)⟩
  have _ : Subsingleton (∀ i : {i : relayNodes d // i.1 ∈ B (l - 1)}, Yhat i.1.1) :=
    ⟨fun f g ↦ funext fun i ↦ False.elim (by rw [hBlm1] at i; exact Finset.notMem_empty _ i.2)⟩
  exact condEntropyRVBits_of_subsingleton_left P _ _

/-- For $l < 0$, $h[A_l(S) \mid \tilde{A}_l(S)] = 0$. -/
theorem layerCondEntropy_activeSet_eq_zero_of_lt [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (Yhat i)]
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (L : Layering d) (S : Finset (Fin d)) {l : ℤ} (hl : l < 0) :
    layerCondEntropy L.three_le P (L.activeSet S) (L.condSet S) l = 0 := by
  apply layerCondEntropy_eq_zero_of_empty
  · exact L.activeSet_of_neg S hl
  · exact L.activeSet_of_neg S (by omega : l - 1 < 0)

/-- For $l > |\mathbf{L}_d|$, $h[A_l(S) \mid \tilde{A}_l(S)] = 0$. -/
theorem layerCondEntropy_activeSet_eq_zero_of_gt [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (Yhat i)]
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (L : Layering d) (S : Finset (Fin d)) {l : ℤ} (hl : (L.numLayers : ℤ) < l) :
    layerCondEntropy L.three_le P (L.activeSet S) (L.condSet S) l = 0 := by
  apply layerCondEntropy_eq_zero_of_empty
  · exact L.activeSet_of_ge S (by omega : (L.numLayers : ℤ) ≤ l)
  · exact L.activeSet_of_ge S (by omega : (L.numLayers : ℤ) ≤ l - 1)

/-- At $S = \emptyset$, $h[A_l(\emptyset) \mid \tilde{A}_l(\emptyset)] = 0$ for all
$l \in \mathbb{Z}$. -/
@[simp] theorem layerCondEntropy_activeSet_empty [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (Yhat i)]
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (L : Layering d) (l : ℤ) :
    layerCondEntropy L.three_le P (L.activeSet ∅) (L.condSet ∅) l = 0 := by
  apply layerCondEntropy_eq_zero_of_empty <;> exact L.activeSet_empty _

/-- Three-set conditional chain-rule identity for $h[\cdot \mid \cdot]$:
if $S_3 \subseteq S_2$ and $S_1 \cap S_2 = \emptyset$ at layers $l$ and $l - 1$, then
$h[S_1 \mid S_2] + h[S_3 \mid S_2 \setminus S_3] = h[S_1 \cup S_3 \mid S_2 \setminus S_3]$. -/
theorem layerCondEntropy_claim1 [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (Yhat i)] (hd : 3 ≤ d)
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (S₁ S₂ S₃ : ℤ → Finset (Fin d)) (l : ℤ)
    (h32_l : S₃ l ⊆ S₂ l) (h32_lm1 : S₃ (l - 1) ⊆ S₂ (l - 1))
    (h12_l : Disjoint (S₁ l) (S₂ l)) (h12_lm1 : Disjoint (S₁ (l - 1)) (S₂ (l - 1))) :
    layerCondEntropy hd P S₁ S₂ l + layerCondEntropy hd P S₃ (fun k ↦ S₂ k \ S₃ k) l =
      layerCondEntropy hd P (fun k ↦ S₁ k ∪ S₃ k) (fun k ↦ S₂ k \ S₃ k) l := by
  classical
  rw [layerCondEntropy_def, layerCondEntropy_def, layerCondEntropy_def]
  have h13_l : Disjoint (S₁ l) (S₃ l) := h12_l.mono_right h32_l
  have h13_lm1 : Disjoint (S₁ (l - 1)) (S₃ (l - 1)) := h12_lm1.mono_right h32_lm1
  have h2_l : S₂ l = S₃ l ∪ (S₂ l \ S₃ l) := (Finset.union_sdiff_of_subset h32_l).symm
  have h2_lm1 : S₂ (l - 1) = S₃ (l - 1) ∪ (S₂ (l - 1) \ S₃ (l - 1)) :=
    (Finset.union_sdiff_of_subset h32_lm1).symm
  let eX2 := (piFinsetCongr (α := X) h2_l).trans
    (piFinsetUnionEquiv (α := X) (Finset.disjoint_sdiff : Disjoint (S₃ l) (S₂ l \ S₃ l)))
  let eYh2 := (yhatSubCongr (Yhat := Yhat) h2_lm1).trans
    (yhatSubUnionEquiv (Yhat := Yhat)
      (Finset.disjoint_sdiff : Disjoint (S₃ (l - 1)) (S₂ (l - 1) \ S₃ (l - 1))))
  let eR : ((∀ i : ↥(S₂ l), X i.1) ×
        (∀ i : {i : relayNodes d // i.1 ∈ S₂ (l - 1)}, Yhat i.1.1) × Y (destNode d hd)) ≃
      ((∀ i : ↥(S₃ l), X i.1) ×
        (∀ i : {i : relayNodes d // i.1 ∈ S₃ (l - 1)}, Yhat i.1.1)) ×
      ((∀ i : ↥(S₂ l \ S₃ l), X i.1) ×
        (∀ i : {i : relayNodes d // i.1 ∈ S₂ (l - 1) \ S₃ (l - 1)}, Yhat i.1.1) ×
        Y (destNode d hd)) :=
    { toFun := fun t ↦ (((eX2 t.1).1, (eYh2 t.2.1).1), ((eX2 t.1).2, (eYh2 t.2.1).2, t.2.2))
      invFun := fun p ↦ (eX2.symm (p.1.1, p.2.1), eYh2.symm (p.1.2, p.2.2.1), p.2.2.2)
      left_inv := fun ⟨x2, yh2, yd⟩ ↦ by simp
      right_inv := fun ⟨⟨x3, yh3⟩, ⟨xd, yhd, yd⟩⟩ ↦ by simp }
  have hR_apply : ∀ ω,
      eR (xSubRV (S₂ l) ω, yhatSubRV (S₂ (l - 1)) ω, yDestRV hd ω) =
        ((xSubRV (S₃ l) ω, yhatSubRV (S₃ (l - 1)) ω),
         (xSubRV (S₂ l \ S₃ l) ω, yhatSubRV (S₂ (l - 1) \ S₃ (l - 1)) ω, yDestRV hd ω)) := by
    intro ω
    refine Prod.ext (Prod.ext (by ext i; simp [eR, eX2]) (by ext i; simp [eR, eYh2]))
      (Prod.ext (by ext i; simp [eR, eX2]) (Prod.ext (by ext i; simp [eR, eYh2]) rfl))
  rw [condEntropyRVBits_equiv_right P eR
      (fun ω ↦ (xSubRV (S₁ l) ω, yhatSubRV (S₁ (l - 1)) ω))
      (fun ω ↦ (xSubRV (S₂ l) ω, yhatSubRV (S₂ (l - 1)) ω, yDestRV hd ω))
      (fun ω ↦ ((xSubRV (S₃ l) ω, yhatSubRV (S₃ (l - 1)) ω),
        (xSubRV (S₂ l \ S₃ l) ω, yhatSubRV (S₂ (l - 1) \ S₃ (l - 1)) ω, yDestRV hd ω)))
      hR_apply,
    add_comm, ← condEntropyRVBits_prod_left P]
  let eX13 := piFinsetUnionEquiv (α := X) h13_l
  let eYh13 := yhatSubUnionEquiv (Yhat := Yhat) h13_lm1
  let eL : ((∀ i : ↥(S₁ l ∪ S₃ l), X i.1) ×
        (∀ i : {i : relayNodes d // i.1 ∈ S₁ (l - 1) ∪ S₃ (l - 1)}, Yhat i.1.1)) ≃
      ((∀ i : ↥(S₁ l), X i.1) ×
        (∀ i : {i : relayNodes d // i.1 ∈ S₁ (l - 1)}, Yhat i.1.1)) ×
      ((∀ i : ↥(S₃ l), X i.1) ×
        (∀ i : {i : relayNodes d // i.1 ∈ S₃ (l - 1)}, Yhat i.1.1)) :=
    { toFun := fun p ↦ (((eX13 p.1).1, (eYh13 p.2).1), ((eX13 p.1).2, (eYh13 p.2).2))
      invFun := fun q ↦ (eX13.symm (q.1.1, q.2.1), eYh13.symm (q.1.2, q.2.2))
      left_inv := fun ⟨x13, yh13⟩ ↦ by simp
      right_inv := fun ⟨⟨x1, yh1⟩, ⟨x3, yh3⟩⟩ ↦ by simp }
  exact (condEntropyRVBits_equiv_left P eL
    (fun ω ↦ (xSubRV (S₁ l ∪ S₃ l) ω, yhatSubRV (S₁ (l - 1) ∪ S₃ (l - 1)) ω))
    (fun ω ↦ ((xSubRV (S₁ l) ω, yhatSubRV (S₁ (l - 1)) ω),
      (xSubRV (S₃ l) ω, yhatSubRV (S₃ (l - 1)) ω)))
    (fun ω ↦ Prod.ext (Prod.ext (by ext i; simp [eL, eX13]) (by ext i; simp [eL, eYh13]))
      (Prod.ext (by ext i; simp [eL, eX13]) (by ext i; simp [eL, eYh13])))
    (fun ω ↦ (xSubRV (S₂ l \ S₃ l) ω, yhatSubRV (S₂ (l - 1) \ S₃ (l - 1)) ω, yDestRV hd ω))).symm

/-- Conditioning monotonicity for `layerCondEntropy`: shrinking the conditioning subsets
`Btilde₂ l ⊆ Btilde₁ l` and `Btilde₂ (l - 1) ⊆ Btilde₁ (l - 1)` cannot decrease
$h[B_l \mid \tilde{B}_l]$. -/
theorem layerCondEntropy_mono_cond [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (Yhat i)] (hd : 3 ≤ d)
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    {B₁ B₂ Btilde₁ Btilde₂ : ℤ → Finset (Fin d)} {l : ℤ}
    (hB_l : B₁ l = B₂ l) (hB_lm1 : B₁ (l - 1) = B₂ (l - 1))
    (hsub_l : Btilde₂ l ⊆ Btilde₁ l) (hsub_lm1 : Btilde₂ (l - 1) ⊆ Btilde₁ (l - 1)) :
    layerCondEntropy hd P B₁ Btilde₁ l ≤ layerCondEntropy hd P B₂ Btilde₂ l := by
  rw [layerCondEntropy_congr hd P hB_l hB_lm1 rfl rfl,
    layerCondEntropy_def, layerCondEntropy_def]
  let g : ((∀ i : ↥(Btilde₁ l), X i.1) ×
        (∀ i : {i : relayNodes d // i.1 ∈ Btilde₁ (l - 1)}, Yhat i.1.1) × Y (destNode d hd)) →
      ((∀ i : ↥(Btilde₂ l), X i.1) ×
        (∀ i : {i : relayNodes d // i.1 ∈ Btilde₂ (l - 1)}, Yhat i.1.1) × Y (destNode d hd)) :=
    fun t ↦ (fun i ↦ t.1 ⟨i.1, hsub_l i.2⟩, fun i ↦ t.2.1 ⟨i.1, hsub_lm1 i.2⟩, t.2.2)
  have hcomp : (fun ω ↦ (xSubRV (Btilde₂ l) ω, yhatSubRV (Btilde₂ (l - 1)) ω, yDestRV hd ω)) =
      g ∘ fun ω ↦ (xSubRV (Btilde₁ l) ω, yhatSubRV (Btilde₁ (l - 1)) ω, yDestRV hd ω) := by
    funext ω
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) rfl)
    · exact (xSubRV_apply (Btilde₂ l) ω i).trans (xSubRV_apply (Btilde₁ l) ω ⟨i.1, hsub_l i.2⟩).symm
    · exact (yhatSubRV_apply (Btilde₂ (l - 1)) ω i).trans
        (yhatSubRV_apply (Btilde₁ (l - 1)) ω ⟨i.1, hsub_lm1 i.2⟩).symm
  rw [hcomp]
  exact condEntropyRVBits_le_comp_right P
    (fun ω ↦ (xSubRV (B₂ l) ω, yhatSubRV (B₂ (l - 1)) ω))
    (fun ω ↦ (xSubRV (Btilde₁ l) ω, yhatSubRV (Btilde₁ (l - 1)) ω, yDestRV hd ω)) g

/-- General nested-prefix telescoping identity: for any $a \in \mathbb{Z}$, $m \in \mathbb{N}$, and
sequence $C : \mathbb{Z} \to \mathrm{Finset}(\mathrm{Fin}\, d)$ monotone on $[a - 1, a + m)$,
$$\sum_{q = a + 1}^{a + m} h[C_q \setminus C_{q-1} \mid C_{q-1}] =
H(X_{C_{a+m} \setminus C_a} \hat{Y}_{C_{a+m-1} \setminus C_{a-1}} \mid
X_{C_a} \hat{Y}_{C_{a-1}} Y_d).$$ -/
theorem sum_layerCondEntropy_telescope [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (Yhat i)] (hd : 3 ≤ d)
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (a : ℤ) (m : ℕ) (C : ℤ → Finset (Fin d))
    (hC : ∀ k : ℤ, a - 1 ≤ k → k < a + (m : ℤ) → C k ⊆ C (k + 1)) :
    ∑ q ∈ Finset.Icc (a + 1) (a + (m : ℤ)),
        layerCondEntropy hd P (fun k ↦ C k \ C (k - 1)) (fun k ↦ C (k - 1)) q =
      condEntropyRVBits P
        (fun ω ↦ (xSubRV (C (a + (m : ℤ)) \ C a) ω,
          yhatSubRV (C (a + (m : ℤ) - 1) \ C (a - 1)) ω))
        (fun ω ↦ (xSubRV (C a) ω, yhatSubRV (C (a - 1)) ω, yDestRV hd ω)) := by
  classical
  induction m with
  | zero =>
    have hIcc : Finset.Icc (a + 1) (a + ((0 : ℕ) : ℤ)) = ∅ := by
      ext q
      simp only [Nat.cast_zero, add_zero, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hIcc, Finset.sum_empty]
    have hX0 : C (a + ((0 : ℕ) : ℤ)) \ C a = ∅ := by simp
    have hY0 : C (a + ((0 : ℕ) : ℤ) - 1) \ C (a - 1) = ∅ := by simp
    have _ : Subsingleton (∀ i : ↥(C (a + ((0 : ℕ) : ℤ)) \ C a), X i.1) :=
      ⟨fun f g ↦ funext fun i ↦ False.elim (by rw [hX0] at i; exact Finset.notMem_empty _ i.2)⟩
    have _ : Subsingleton
        (∀ i : {i : relayNodes d // i.1 ∈ C (a + ((0 : ℕ) : ℤ) - 1) \ C (a - 1)}, Yhat i.1.1) :=
      ⟨fun f g ↦ funext fun i ↦
        False.elim (by rw [hY0] at i; exact Finset.notMem_empty _ i.2)⟩
    exact (condEntropyRVBits_of_subsingleton_left P _ _).symm
  | succ k ih =>
    have hC_k : ∀ j : ℤ, a - 1 ≤ j → j < a + (k : ℤ) → C j ⊆ C (j + 1) :=
      fun j hj1 hj2 ↦ hC j hj1 (by push_cast; omega)
    have hmono : ∀ u v : ℤ, a - 1 ≤ u → u ≤ v → v ≤ a + ((k + 1 : ℕ) : ℤ) → C u ⊆ C v := by
      intro u v hu huv hv
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, v = u + (n : ℤ) := ⟨(v - u).toNat, by omega⟩
      induction n with
      | zero => simp
      | succ n ihn =>
        have huv' : u ≤ u + (n : ℤ) := by omega
        have hv' : u + (n : ℤ) ≤ a + ((k + 1 : ℕ) : ℤ) := by push_cast at hv ⊢; omega
        have hstep : C (u + (n : ℤ)) ⊆ C (u + ((n + 1 : ℕ) : ℤ)) := by
          have h1 := hC (u + n) (by omega) (by push_cast at hv ⊢; omega)
          rwa [show u + (n : ℤ) + 1 = u + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at h1
        exact (ihn huv' hv').trans hstep
    have hIcc : Finset.Icc (a + 1) (a + ((k + 1 : ℕ) : ℤ)) =
        insert (a + ((k + 1 : ℕ) : ℤ)) (Finset.Icc (a + 1) (a + (k : ℤ))) := by
      ext q
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : a + ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (a + 1) (a + (k : ℤ)) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotMem, ih hC_k, layerCondEntropy_def]
    have hsub1 : a + ((k + 1 : ℕ) : ℤ) - 1 = a + (k : ℤ) := by push_cast; ring
    have hCa_Ck : C a ⊆ C (a + (k : ℤ)) :=
      hmono a (a + k) (by omega) (by omega) (by push_cast; omega)
    have hCam1_Ckm1 : C (a - 1) ⊆ C (a + (k : ℤ) - 1) :=
      hmono (a - 1) (a + k - 1) le_rfl (by omega) (by push_cast; omega)
    have hCk_eq : C (a + (k : ℤ)) = (C (a + (k : ℤ)) \ C a) ∪ C a :=
      (Finset.sdiff_union_of_subset hCa_Ck).symm
    have hCkm1_eq : C (a + (k : ℤ) - 1) = (C (a + (k : ℤ) - 1) \ C (a - 1)) ∪ C (a - 1) :=
      (Finset.sdiff_union_of_subset hCam1_Ckm1).symm
    let eXk := (piFinsetCongr (α := X) hCk_eq).trans
      (piFinsetUnionEquiv (α := X) (Finset.sdiff_disjoint : Disjoint (C (a + k) \ C a) (C a)))
    let eYhk := (yhatSubCongr (Yhat := Yhat) hCkm1_eq).trans
      (yhatSubUnionEquiv (Yhat := Yhat)
        (Finset.sdiff_disjoint : Disjoint (C (a + k - 1) \ C (a - 1)) (C (a - 1))))
    let eXstep := piFinsetCongr (α := X) (congrArg C hsub1)
    let eYhstep := yhatSubCongr (Yhat := Yhat) (congrArg (fun z ↦ C (z - 1)) hsub1)
    let eRk : ((∀ i : ↥(C (a + ((k + 1 : ℕ) : ℤ) - 1)), X i.1) ×
          (∀ i : {i : relayNodes d // i.1 ∈ C (a + ((k + 1 : ℕ) : ℤ) - 1 - 1)}, Yhat i.1.1) ×
          Y (destNode d hd)) ≃
        ((∀ i : ↥(C (a + k) \ C a), X i.1) ×
          (∀ i : {i : relayNodes d // i.1 ∈ C (a + k - 1) \ C (a - 1)}, Yhat i.1.1)) ×
        ((∀ i : ↥(C a), X i.1) ×
          (∀ i : {i : relayNodes d // i.1 ∈ C (a - 1)}, Yhat i.1.1) × Y (destNode d hd)) :=
      { toFun := fun t ↦
          (((eXk (eXstep t.1)).1, (eYhk (eYhstep t.2.1)).1),
           ((eXk (eXstep t.1)).2, (eYhk (eYhstep t.2.1)).2, t.2.2))
        invFun := fun p ↦
          (eXstep.symm (eXk.symm (p.1.1, p.2.1)),
           eYhstep.symm (eYhk.symm (p.1.2, p.2.2.1)), p.2.2.2)
        left_inv := fun ⟨x, yh, yd⟩ ↦ by
          refine Prod.ext ?_ (Prod.ext ?_ rfl)
          · exact (congrArg eXstep.symm (eXk.symm_apply_apply (eXstep x))).trans
              (eXstep.symm_apply_apply x)
          · exact (congrArg eYhstep.symm (eYhk.symm_apply_apply (eYhstep yh))).trans
              (eYhstep.symm_apply_apply yh)
        right_inv := fun ⟨⟨x1, yh1⟩, ⟨x2, yh2, yd⟩⟩ ↦ by
          dsimp only
          have hx : eXk (eXstep (eXstep.symm (eXk.symm (x1, x2)))) = (x1, x2) :=
            (congrArg eXk (eXstep.apply_symm_apply _)).trans (eXk.apply_symm_apply (x1, x2))
          have hy : eYhk (eYhstep (eYhstep.symm (eYhk.symm (yh1, yh2)))) = (yh1, yh2) :=
            (congrArg eYhk (eYhstep.apply_symm_apply _)).trans (eYhk.apply_symm_apply (yh1, yh2))
          rw [hx, hy] }
    have hRk_apply : ∀ ω,
        eRk (xSubRV (C (a + ((k + 1 : ℕ) : ℤ) - 1)) ω,
             yhatSubRV (C (a + ((k + 1 : ℕ) : ℤ) - 1 - 1)) ω, yDestRV hd ω) =
          ((xSubRV (C (a + k) \ C a) ω, yhatSubRV (C (a + k - 1) \ C (a - 1)) ω),
           (xSubRV (C a) ω, yhatSubRV (C (a - 1)) ω, yDestRV hd ω)) := by
      intro ω
      refine Prod.ext (Prod.ext (by ext i; simp [eRk, eXk, eXstep])
          (by ext i; simp [eRk, eYhk, eYhstep]))
        (Prod.ext (by ext i; simp [eRk, eXk, eXstep])
          (Prod.ext (by ext i; simp [eRk, eYhk, eYhstep]) rfl))
    rw [condEntropyRVBits_equiv_right P eRk
        (fun ω ↦ (xSubRV (C (a + ((k + 1 : ℕ) : ℤ)) \ C (a + ((k + 1 : ℕ) : ℤ) - 1)) ω,
          yhatSubRV (C (a + ((k + 1 : ℕ) : ℤ) - 1) \ C (a + ((k + 1 : ℕ) : ℤ) - 1 - 1)) ω))
        (fun ω ↦ (xSubRV (C (a + ((k + 1 : ℕ) : ℤ) - 1)) ω,
          yhatSubRV (C (a + ((k + 1 : ℕ) : ℤ) - 1 - 1)) ω, yDestRV hd ω))
        (fun ω ↦ ((xSubRV (C (a + k) \ C a) ω, yhatSubRV (C (a + k - 1) \ C (a - 1)) ω),
          (xSubRV (C a) ω, yhatSubRV (C (a - 1)) ω, yDestRV hd ω)))
        hRk_apply,
      add_comm, ← condEntropyRVBits_prod_left P]
    have hCk_Ckp1 : C (a + (k : ℤ)) ⊆ C (a + ((k + 1 : ℕ) : ℤ)) :=
      hmono (a + k) (a + (k + 1 : ℕ)) (by omega) (by push_cast; omega) le_rfl
    have hCkm1_Ck : C (a + (k : ℤ) - 1) ⊆ C (a + (k : ℤ)) :=
      hmono (a + k - 1) (a + k) (by omega) (by omega) (by push_cast; omega)
    have hX_split : C (a + ((k + 1 : ℕ) : ℤ)) \ C a =
        (C (a + ((k + 1 : ℕ) : ℤ)) \ C (a + ((k + 1 : ℕ) : ℤ) - 1)) ∪
          (C (a + (k : ℤ)) \ C a) := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_union, hsub1]
      exact ⟨fun ⟨h1, h2⟩ ↦ if h : i ∈ C (a + k) then Or.inr ⟨h, h2⟩ else Or.inl ⟨h1, h⟩,
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, fun ha ↦ h2 (hCa_Ck ha)⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨hCk_Ckp1 h1, h2⟩)⟩
    have hX_disj : Disjoint
        (C (a + ((k + 1 : ℕ) : ℤ)) \ C (a + ((k + 1 : ℕ) : ℤ) - 1))
        (C (a + (k : ℤ)) \ C a) := by
      rw [hsub1, Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hYh_split : C (a + ((k + 1 : ℕ) : ℤ) - 1) \ C (a - 1) =
        (C (a + ((k + 1 : ℕ) : ℤ) - 1) \ C (a + ((k + 1 : ℕ) : ℤ) - 1 - 1)) ∪
          (C (a + (k : ℤ) - 1) \ C (a - 1)) := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_union, hsub1]
      exact ⟨fun ⟨h1, h2⟩ ↦ if h : i ∈ C (a + k - 1) then Or.inr ⟨h, h2⟩ else Or.inl ⟨h1, h⟩,
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, fun ha ↦ h2 (hCam1_Ckm1 ha)⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨hCkm1_Ck h1, h2⟩)⟩
    have hYh_disj : Disjoint
        (C (a + ((k + 1 : ℕ) : ℤ) - 1) \ C (a + ((k + 1 : ℕ) : ℤ) - 1 - 1))
        (C (a + (k : ℤ) - 1) \ C (a - 1)) := by
      rw [hsub1, Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    let eXL := (piFinsetCongr (α := X) hX_split).trans (piFinsetUnionEquiv (α := X) hX_disj)
    let eYhL := (yhatSubCongr (Yhat := Yhat) hYh_split).trans
      (yhatSubUnionEquiv (Yhat := Yhat) hYh_disj)
    let eL : ((∀ i : ↥(C (a + ((k + 1 : ℕ) : ℤ)) \ C a), X i.1) ×
          (∀ i : {i : relayNodes d // i.1 ∈ C (a + ((k + 1 : ℕ) : ℤ) - 1) \ C (a - 1)},
            Yhat i.1.1)) ≃
        ((∀ i : ↥(C (a + ((k + 1 : ℕ) : ℤ)) \ C (a + ((k + 1 : ℕ) : ℤ) - 1)), X i.1) ×
          (∀ i : {i : relayNodes d // i.1 ∈ C (a + ((k + 1 : ℕ) : ℤ) - 1) \
            C (a + ((k + 1 : ℕ) : ℤ) - 1 - 1)}, Yhat i.1.1)) ×
        ((∀ i : ↥(C (a + k) \ C a), X i.1) ×
          (∀ i : {i : relayNodes d // i.1 ∈ C (a + k - 1) \ C (a - 1)}, Yhat i.1.1)) :=
      { toFun := fun p ↦ (((eXL p.1).1, (eYhL p.2).1), ((eXL p.1).2, (eYhL p.2).2))
        invFun := fun q ↦ (eXL.symm (q.1.1, q.2.1), eYhL.symm (q.1.2, q.2.2))
        left_inv := fun ⟨x, yh⟩ ↦ by simp
        right_inv := fun ⟨⟨x1, yh1⟩, ⟨x2, yh2⟩⟩ ↦ by simp }
    exact (condEntropyRVBits_equiv_left P eL
      (fun ω ↦ (xSubRV (C (a + ((k + 1 : ℕ) : ℤ)) \ C a) ω,
        yhatSubRV (C (a + ((k + 1 : ℕ) : ℤ) - 1) \ C (a - 1)) ω))
      (fun ω ↦ ((xSubRV (C (a + ((k + 1 : ℕ) : ℤ)) \ C (a + ((k + 1 : ℕ) : ℤ) - 1)) ω,
          yhatSubRV (C (a + ((k + 1 : ℕ) : ℤ) - 1) \ C (a + ((k + 1 : ℕ) : ℤ) - 1 - 1)) ω),
        (xSubRV (C (a + k) \ C a) ω, yhatSubRV (C (a + k - 1) \ C (a - 1)) ω)))
      (fun ω ↦ Prod.ext (Prod.ext (by ext i; simp [eL, eXL]) (by ext i; simp [eL, eYhL]))
          (Prod.ext (by ext i; simp [eL, eXL]) (by ext i; simp [eL, eYhL])))
      (fun ω ↦ (xSubRV (C a) ω, yhatSubRV (C (a - 1)) ω, yDestRV hd ω))).symm

/-- Full-set telescoping identity:
$\sum_{l = 0}^{|\mathbf{L}_d|} h[A_l(\mathcal{S}(d)) \mid \tilde{A}_l(\mathcal{S}(d))] =
H(X_{\mathcal{S}(d)} \hat{Y}_{\mathcal{S}(d)} \mid Y_d)$. -/
theorem sum_layerCondEntropy_full [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (Yhat i)]
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (L : Layering d) :
    ∑ l ∈ Finset.Icc (0 : ℤ) (L.numLayers : ℤ),
        layerCondEntropy L.three_le P (L.activeSet (relayNodes d)) (L.condSet (relayNodes d)) l =
      condEntropyRVBits P (xySubRV (relayNodes d))
        (fun ω ↦ (xySubRV (relayNodes d \ relayNodes d) ω, yDestRV L.three_le ω)) := by
  have hC : ∀ k : ℤ, (-1 : ℤ) - 1 ≤ k → k < (-1 : ℤ) + ((L.numLayers + 1 : ℕ) : ℤ) →
      L.prefixLayers k ⊆ L.prefixLayers (k + 1) := fun k _ _ ↦ L.prefixLayers_mono (by omega)
  have hterm : ∀ q ∈ Finset.Icc ((-1 : ℤ) + 1) ((-1 : ℤ) + ((L.numLayers + 1 : ℕ) : ℤ)),
      layerCondEntropy L.three_le P (L.activeSet (relayNodes d)) (L.condSet (relayNodes d)) q =
        layerCondEntropy L.three_le P (fun k ↦ L.prefixLayers k \ L.prefixLayers (k - 1))
          (fun k ↦ L.prefixLayers (k - 1)) q := by
    intro q _
    apply layerCondEntropy_congr
    · rw [L.activeSet_relayNodes, L.layerSet_eq_prefixLayers_sdiff]
    · rw [L.activeSet_relayNodes, L.layerSet_eq_prefixLayers_sdiff]
    · exact L.condSet_relayNodes q
    · exact L.condSet_relayNodes (q - 1)
  have hIcc_eq : Finset.Icc (0 : ℤ) (L.numLayers : ℤ) =
      Finset.Icc ((-1 : ℤ) + 1) ((-1 : ℤ) + ((L.numLayers + 1 : ℕ) : ℤ)) := by
    ext q; simp only [Finset.mem_Icc]; omega
  rw [hIcc_eq, Finset.sum_congr rfl hterm,
    sum_layerCondEntropy_telescope L.three_le P (-1) (L.numLayers + 1) L.prefixLayers hC]
  have hC1 : L.prefixLayers ((-1 : ℤ) + ((L.numLayers + 1 : ℕ) : ℤ)) \ L.prefixLayers (-1) =
      relayNodes d := by
    rw [L.prefixLayers_of_ge_numLayers_sub_one (by push_cast; omega),
      L.prefixLayers_of_neg (by omega), Finset.sdiff_empty]
  have hC2 : L.prefixLayers ((-1 : ℤ) + ((L.numLayers + 1 : ℕ) : ℤ) - 1) \
      L.prefixLayers ((-1 : ℤ) - 1) = relayNodes d := by
    rw [L.prefixLayers_of_ge_numLayers_sub_one (by push_cast; omega),
      L.prefixLayers_of_neg (by omega), Finset.sdiff_empty]
  have hC3 : L.prefixLayers (-1) = ∅ := L.prefixLayers_of_neg (by omega)
  have hC4 : L.prefixLayers ((-1 : ℤ) - 1) = ∅ := L.prefixLayers_of_neg (by omega)
  let eL := (piFinsetCongr (α := X) hC1).prodCongr (yhatSubCongr (Yhat := Yhat) hC2)
  let eR : ((∀ i : ↥(L.prefixLayers (-1)), X i.1) ×
        (∀ i : {i : relayNodes d // i.1 ∈ L.prefixLayers ((-1 : ℤ) - 1)}, Yhat i.1.1) ×
        Y (destNode d L.three_le)) ≃
      ((∀ i : ↥(relayNodes d \ relayNodes d), X i.1) ×
        (∀ i : {i : relayNodes d // i.1 ∈ relayNodes d \ relayNodes d}, Yhat i.1.1)) ×
      Y (destNode d L.three_le) :=
    { toFun := fun t ↦
        ((piFinsetCongr (α := X) (hC3.trans sdiff_self.symm) t.1,
          yhatSubCongr (Yhat := Yhat) (hC4.trans sdiff_self.symm) t.2.1), t.2.2)
      invFun := fun p ↦
        ((piFinsetCongr (α := X) (hC3.trans sdiff_self.symm)).symm p.1.1,
         (yhatSubCongr (Yhat := Yhat) (hC4.trans sdiff_self.symm)).symm p.1.2, p.2)
      left_inv := fun ⟨x, yh, yd⟩ ↦ by simp
      right_inv := fun ⟨⟨x, yh⟩, yd⟩ ↦ by simp }
  have hL := condEntropyRVBits_equiv_left P eL
    (fun ω ↦ (xSubRV (L.prefixLayers ((-1 : ℤ) + ((L.numLayers + 1 : ℕ) : ℤ)) \
        L.prefixLayers (-1)) ω,
      yhatSubRV (L.prefixLayers ((-1 : ℤ) + ((L.numLayers + 1 : ℕ) : ℤ) - 1) \
        L.prefixLayers ((-1 : ℤ) - 1)) ω))
    (fun ω ↦ (xSubRV (relayNodes d) ω, yhatSubRV (relayNodes d) ω))
    (fun ω ↦ Prod.ext (by ext i; simp [eL]) (by ext i; simp [eL]))
    (fun ω ↦ (xSubRV (L.prefixLayers (-1)) ω, yhatSubRV (L.prefixLayers ((-1 : ℤ) - 1)) ω,
      yDestRV L.three_le ω))
  have hR := condEntropyRVBits_equiv_right P eR
    (fun ω ↦ (xSubRV (relayNodes d) ω, yhatSubRV (relayNodes d) ω))
    (fun ω ↦ (xSubRV (L.prefixLayers (-1)) ω, yhatSubRV (L.prefixLayers ((-1 : ℤ) - 1)) ω,
      yDestRV L.three_le ω))
    (fun ω ↦ ((xSubRV (relayNodes d \ relayNodes d) ω,
      yhatSubRV (relayNodes d \ relayNodes d) ω), yDestRV L.three_le ω))
    (fun ω ↦ Prod.ext (Prod.ext (by ext i; simp [eR]) (by ext i; simp [eR])) rfl)
  have hxyL : (fun ω ↦ (xSubRV (relayNodes d) ω, yhatSubRV (relayNodes d) ω)) =
      xySubRV (X := X) (Y := Y) (Yhat := Yhat) (relayNodes d) := by
    funext ω; exact (xySubRV_apply (relayNodes d) ω).symm
  have hxyR : (fun ω ↦ ((xSubRV (relayNodes d \ relayNodes d) ω,
        yhatSubRV (relayNodes d \ relayNodes d) ω), yDestRV L.three_le ω)) =
      (fun ω ↦ (xySubRV (X := X) (Y := Y) (Yhat := Yhat) (relayNodes d \ relayNodes d) ω,
        yDestRV (X := X) (Y := Y) (Yhat := Yhat) L.three_le ω)) := by
    funext ω; simp only [xySubRV_apply]
  have hxy := hL.trans hR
  rw [hxyL, hxyR] at hxy
  exact hxy

/-- At $S = \mathcal{S}(d)$, the layering rate bound coincides with the composite rate bound. -/
theorem layerRateBound_full_eq_compositeRateBound [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (Yhat i)]
    (P : PMF ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)))
    (L : Layering d) :
    layerRateBound P L (relayNodes d) = compositeRateBound L.three_le P (relayNodes d) := by
  rw [layerRateBound_def, compositeRateBound_def, sum_layerCondEntropy_full]

end LayerCondEntropyProps

end Papers.arxiv_2209_10017
