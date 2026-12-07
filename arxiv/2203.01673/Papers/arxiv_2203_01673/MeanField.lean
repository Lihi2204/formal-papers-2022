module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charo I. del Genio, Sergio Faci-Lázaro,
   Jesús Gómez-Gardeñes, Stefano Boccaletti, "Mean-field nature of synchronization stability in
   networks with multiple interaction layers", arXiv:2203.01673 (v2),
   https://arxiv.org/abs/2203.01673. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01673.SpectralDistance
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.NormNum

/-!
# Mean-Field Spectral Overlap Matrix and Angle Calibration

Formalizes the infinitesimal planar rotation generators $\mathbf{R}^{(r,s)}(\varepsilon)$, their
exact commutativity on disjoint 2-planes vs. $N = 4$ non-commutativity when sharing an axis, the
mean-field spectral overlap matrix $\boldsymbol\Gamma^{(\alpha),\mathrm{MF}}(\varepsilon)$
(`\eqref{GammaMF}`), its additive Lie-algebra decomposition, its first-order orthogonality, and
the rotation-angle calibration $\varepsilon^{(\alpha)} = \sqrt{\ell_{\alpha,1}/((N-1)(N-2))}$
(`\eqref{epsi}`) of del Genio et al. (`arXiv:2203.01673v2`).

## Main declarations

- `planarRotation`: Infinitesimal planar rotation matrix $\mathbf{R}^{(r,s)}(\varepsilon)$.
- `planarRotation_commute_of_disjoint` & `planarRotation_not_commute_counterexample`: Exact
  commutativity for disjoint 2-planes and an $N = 4$ counterexample for overlapping 2-planes.
- `meanFieldGamma`: Mean-field overlap matrix $\boldsymbol\Gamma^{\mathrm{MF}}(\varepsilon)$
  (`\eqref{GammaMF}`).
- `meanFieldGamma_eq_one_add_sum_planar`: Additive decomposition
  $\boldsymbol\Gamma^{\mathrm{MF}}(\varepsilon) = \mathbf{I} + \sum_{0 < r < s}
  (\mathbf{R}^{(r,s)}(\varepsilon) - \mathbf{I})$.
- `meanFieldGamma_orthogonal_firstOrder`: First-order orthogonality
  $\boldsymbol\Gamma^{\mathrm{MF}}(\varepsilon)
  (\boldsymbol\Gamma^{\mathrm{MF}}(\varepsilon))^{\mathrm T} = \mathbf{I} + O(\varepsilon^2)$.
- `dynamicalDistanceFunc_meanFieldGamma` & `meanFieldAngle`: Calibration
  $\varepsilon^{(\alpha)} = \sqrt{\ell_{\alpha,0}/((N-1)(N-2))}$ (`\eqref{epsi}`).

## Source correspondence

- `QIsynch.tex`, Results ("Mean-field theory", lines 221–296, Eqs.
  `\eqref{GammaMF}` and `\eqref{epsi}`) and Discussion (lines 462–465).

## Formalization Notes

- `QIsynch.tex:258-260`: Prose states that all planar rotation matrices $\mathbf{R}^{(r,s)}$
  commute; in fact, $\mathbf{R}^{(r,s)}(\varepsilon)$ and $\mathbf{R}^{(u,v)}(\varepsilon)$
  commute exactly only when $\{r,s\} = \{u,v\}$ or $\{r,s\} \cap \{u,v\} = \emptyset$, and
  commute to first order in $\varepsilon$ ($O(\varepsilon^2)$ commutator) when overlapping.
-/

namespace Papers.arxiv_2203_01673

open Matrix Finset

public section

/-- Infinitesimal planar rotation matrix $\mathbf{R}^{(r,s)}(\varepsilon)$ acting on the
2-dimensional subspace spanned by the $r$-th and $s$-th eigenvectors (`Results: Mean-field
theory`, lines 248–256). -/
@[expose] def planarRotation {N : ℕ} (r s : Fin N) (ε : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if i = r ∧ j = s then -ε
    else if i = s ∧ j = r then ε
    else 0

lemma planarRotation_def {N : ℕ} (r s : Fin N) (ε : ℝ) :
    planarRotation r s ε =
      Matrix.of fun i j ↦
        if i = j then 1
        else if i = r ∧ j = s then -ε
        else if i = s ∧ j = r then ε
        else 0 :=
  rfl

@[simp]
lemma planarRotation_apply {N : ℕ} (r s : Fin N) (ε : ℝ) (i j : Fin N) :
    planarRotation r s ε i j =
      if i = j then 1
      else if i = r ∧ j = s then -ε
      else if i = s ∧ j = r then ε
      else 0 :=
  rfl

private lemma planarRotation_eq_one_add {N : ℕ} {r s : Fin N} (hrs : r ≠ s) (ε : ℝ) :
    planarRotation r s ε =
      1 + (-ε) • Matrix.single r s (1 : ℝ) + ε • Matrix.single s r (1 : ℝ) := by
  ext i j
  simp only [planarRotation_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.single_apply]
  by_cases hij : i = j
  · subst hij
    have hnr : ¬ (r = i ∧ s = i) := fun h ↦ hrs (h.1.trans h.2.symm)
    have hns : ¬ (s = i ∧ r = i) := fun h ↦ hrs (h.2.trans h.1.symm)
    simp [hnr, hns]
  · simp only [hij, ↓reduceIte, zero_add]
    by_cases h1 : i = r ∧ j = s
    · rcases h1 with ⟨rfl, rfl⟩
      have hsr : ¬ (i = j ∧ j = i) := fun h ↦ hij h.1
      simp [hij, Ne.symm hij]
    · by_cases h2 : i = s ∧ j = r
      · rcases h2 with ⟨rfl, rfl⟩
        simp [hij, Ne.symm hij]
      · have h1' : ¬ (r = i ∧ s = j) := fun h ↦ h1 ⟨h.1.symm, h.2.symm⟩
        have h2' : ¬ (s = i ∧ r = j) := fun h ↦ h2 ⟨h.1.symm, h.2.symm⟩
        simp [h1, h1', h2, h2']

/-- Planar rotations in disjoint coordinate 2-planes commute exactly. -/
theorem planarRotation_commute_of_disjoint {N : ℕ} {r s u v : Fin N} (ε : ℝ)
    (hrs : r ≠ s) (huv : u ≠ v)
    (hdisj : r ≠ u ∧ r ≠ v ∧ s ≠ u ∧ s ≠ v) :
    planarRotation r s ε * planarRotation u v ε =
      planarRotation u v ε * planarRotation r s ε := by
  rcases hdisj with ⟨hru, hrv, hsu, hsv⟩
  rw [planarRotation_eq_one_add hrs, planarRotation_eq_one_add huv]
  have hsu1 : Matrix.single r s (1 : ℝ) * Matrix.single u v (1 : ℝ) = 0 :=
    Matrix.single_mul_single_of_ne 1 r s u hsu 1
  have hsv1 : Matrix.single r s (1 : ℝ) * Matrix.single v u (1 : ℝ) = 0 :=
    Matrix.single_mul_single_of_ne 1 r s v hsv 1
  have hru1 : Matrix.single s r (1 : ℝ) * Matrix.single u v (1 : ℝ) = 0 :=
    Matrix.single_mul_single_of_ne 1 s r u hru 1
  have hrv1 : Matrix.single s r (1 : ℝ) * Matrix.single v u (1 : ℝ) = 0 :=
    Matrix.single_mul_single_of_ne 1 s r v hrv 1
  have hvr1 : Matrix.single u v (1 : ℝ) * Matrix.single r s (1 : ℝ) = 0 :=
    Matrix.single_mul_single_of_ne 1 u v r hrv.symm 1
  have hvs1 : Matrix.single u v (1 : ℝ) * Matrix.single s r (1 : ℝ) = 0 :=
    Matrix.single_mul_single_of_ne 1 u v s hsv.symm 1
  have hur1 : Matrix.single v u (1 : ℝ) * Matrix.single r s (1 : ℝ) = 0 :=
    Matrix.single_mul_single_of_ne 1 v u r hru.symm 1
  have hus1 : Matrix.single v u (1 : ℝ) * Matrix.single s r (1 : ℝ) = 0 :=
    Matrix.single_mul_single_of_ne 1 v u s hsu.symm 1
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    hsu1, hsv1, hru1, hrv1, hvr1, hvs1, hur1, hus1, smul_zero, add_zero]
  abel

/-- Counterexample showing that planar rotations $\mathbf{R}^{(1,2)}(\varepsilon)$ and
$\mathbf{R}^{(2,3)}(\varepsilon)$ sharing a coordinate axis do not commute in general
(`N = 4`, `ε = 1 / 10`). -/
theorem planarRotation_not_commute_counterexample :
    planarRotation (1 : Fin 4) 2 (1 / 10) * planarRotation (2 : Fin 4) 3 (1 / 10) ≠
      planarRotation (2 : Fin 4) 3 (1 / 10) * planarRotation (1 : Fin 4) 2 (1 / 10) := by
  intro h
  have hentry := congrFun (congrFun h 1) 3
  simp only [Matrix.mul_apply, Fin.sum_univ_four, planarRotation_apply] at hentry
  norm_num at hentry

/-- Mean-field spectral overlap matrix $\boldsymbol\Gamma^{(\alpha),\mathrm{MF}}(\varepsilon)$
(`Eq. \eqref{GammaMF}`, lines 264–272 and 303–311):
diagonal entries $1$, upper-triangle transverse entries ($0 < i < j$) equal to $-\varepsilon$,
lower-triangle transverse entries ($0 < j < i$) equal to $\varepsilon$, and $0$ in row/column $0$
off the $(0,0)$ entry. -/
@[expose] def meanFieldGamma {N : ℕ} (ε : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun (i j : Fin N) ↦
    if i = j then 1
    else if i.val < j.val ∧ 0 < i.val then -ε
    else if j.val < i.val ∧ 0 < j.val then ε
    else 0

lemma meanFieldGamma_def {N : ℕ} (ε : ℝ) :
    meanFieldGamma ε =
      Matrix.of fun (i j : Fin N) ↦
        if i = j then 1
        else if i.val < j.val ∧ 0 < i.val then -ε
        else if j.val < i.val ∧ 0 < j.val then ε
        else 0 :=
  rfl

@[simp]
lemma meanFieldGamma_apply {N : ℕ} (ε : ℝ) (i j : Fin N) :
    meanFieldGamma ε i j =
      if i = j then 1
      else if i.val < j.val ∧ 0 < i.val then -ε
      else if j.val < i.val ∧ 0 < j.val then ε
      else 0 :=
  rfl

/-- Additive Lie-algebra decomposition $\boldsymbol\Gamma^{\mathrm{MF}}(\varepsilon) =
\mathbf{I} + \sum_{0 < r < s} (\mathbf{R}^{(r,s)}(\varepsilon) - \mathbf{I})$
(`Results: Mean-field theory`, lines 239–272). -/
theorem meanFieldGamma_eq_one_add_sum_planar {N : ℕ} (ε : ℝ) :
    meanFieldGamma ε =
      1 + ∑ r : Fin N, ∑ s : Fin N,
        if 0 < r.val ∧ r.val < s.val then planarRotation r s ε - 1 else 0 := by
  ext i j
  simp only [meanFieldGamma_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, left_eq_add]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs <;> simp [planarRotation_apply]
  · simp only [hij, ↓reduceIte, zero_add]
    have hterm : ∀ r s : Fin N,
        (if 0 < r.val ∧ r.val < s.val then planarRotation r s ε - 1 else 0) i j =
          if 0 < r.val ∧ r.val < s.val ∧ ((i = r ∧ j = s) ∨ (i = s ∧ j = r)) then
            if i = r ∧ j = s then -ε else ε
          else 0 := by
      intro r s
      by_cases hrs : 0 < r.val ∧ r.val < s.val
      · simp only [hrs, true_and, ↓reduceIte, Matrix.sub_apply, planarRotation_apply, hij,
          Matrix.one_apply, sub_zero]
        by_cases h1 : i = r ∧ j = s <;> by_cases h2 : i = s ∧ j = r
        · exfalso; rcases h1 with ⟨rfl, rfl⟩; exact hij h2.1
        · simp [h1]
        · simp [h2]
        · simp [h1, h2]
      · simp only [hrs, ↓reduceIte, Matrix.zero_apply]
        by_cases hc : 0 < r.val ∧ r.val < s.val ∧ ((i = r ∧ j = s) ∨ (i = s ∧ j = r))
        · exact False.elim (hrs ⟨hc.1, hc.2.1⟩)
        · rw [ite_eq_right_iff.mpr (fun hy ↦ False.elim (hc hy))]
    simp_rw [hterm]
    have hji : j ≠ i := fun h ↦ hij h.symm
    by_cases hlt : i.val < j.val ∧ 0 < i.val
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
      rw [← Finset.add_sum_erase Finset.univ
        (fun r ↦ ∑ s : Fin N,
          if 0 < r.val ∧ r.val < s.val ∧ ((i = r ∧ j = s) ∨ (i = s ∧ j = r)) then
            if i = r ∧ j = s then -ε else ε
          else 0)
        (Finset.mem_univ i)]
      have hother_r :
          (∑ r ∈ Finset.univ.erase i, ∑ s : Fin N,
            if 0 < r.val ∧ r.val < s.val ∧ ((i = r ∧ j = s) ∨ (i = s ∧ j = r)) then
              if i = r ∧ j = s then -ε else ε
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun s _ ↦ ?_
        have hir : i ≠ r := (Finset.ne_of_mem_erase hr).symm
        by_cases hc : 0 < r.val ∧ r.val < s.val ∧ ((i = r ∧ j = s) ∨ (i = s ∧ j = r))
        · rcases hc.2.2 with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact False.elim (hir h1)
          · subst h1; subst h2; exfalso; omega
        · rw [ite_eq_right_iff.mpr (fun hy ↦ False.elim (hc hy))]
      rw [hother_r, add_zero, ← Finset.add_sum_erase Finset.univ
        (fun s ↦
          if 0 < i.val ∧ i.val < s.val ∧ ((i = i ∧ j = s) ∨ (i = s ∧ j = i)) then
            if i = i ∧ j = s then -ε else ε
          else 0)
        (Finset.mem_univ j)]
      have hother_s :
          (∑ s ∈ Finset.univ.erase j,
            if 0 < i.val ∧ i.val < s.val ∧ ((i = i ∧ j = s) ∨ (i = s ∧ j = i)) then
              if i = i ∧ j = s then -ε else ε
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hjs : j ≠ s := (Finset.ne_of_mem_erase hs).symm
        simp [hji, hjs]
      rw [hother_s, add_zero]
      simp [hlt.2, hlt.1]
    · by_cases hgt : j.val < i.val ∧ 0 < j.val
      · have hlt' : ¬ (i.val < j.val ∧ 0 < i.val) := by omega
        rw [ite_eq_right_iff.mpr (fun hy ↦ False.elim (hlt' hy)),
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hgt))]
        rw [← Finset.add_sum_erase Finset.univ
          (fun r ↦ ∑ s : Fin N,
            if 0 < r.val ∧ r.val < s.val ∧ ((i = r ∧ j = s) ∨ (i = s ∧ j = r)) then
              if i = r ∧ j = s then -ε else ε
            else 0)
          (Finset.mem_univ j)]
        have hother_r :
            (∑ r ∈ Finset.univ.erase j, ∑ s : Fin N,
              if 0 < r.val ∧ r.val < s.val ∧ ((i = r ∧ j = s) ∨ (i = s ∧ j = r)) then
                if i = r ∧ j = s then -ε else ε
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun s _ ↦ ?_
          have hjr : j ≠ r := (Finset.ne_of_mem_erase hr).symm
          by_cases hc : 0 < r.val ∧ r.val < s.val ∧ ((i = r ∧ j = s) ∨ (i = s ∧ j = r))
          · rcases hc.2.2 with ⟨h1, _⟩ | ⟨_, h2⟩
            · subst h1; exfalso; omega
            · exact False.elim (hjr h2)
          · rw [ite_eq_right_iff.mpr (fun hy ↦ False.elim (hc hy))]
        rw [hother_r, add_zero, ← Finset.add_sum_erase Finset.univ
          (fun s ↦
            if 0 < j.val ∧ j.val < s.val ∧ ((i = j ∧ j = s) ∨ (i = s ∧ j = j)) then
              if i = j ∧ j = s then -ε else ε
            else 0)
          (Finset.mem_univ i)]
        have hother_s :
            (∑ s ∈ Finset.univ.erase i,
              if 0 < j.val ∧ j.val < s.val ∧ ((i = j ∧ j = s) ∨ (i = s ∧ j = j)) then
                if i = j ∧ j = s then -ε else ε
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          have his : i ≠ s := (Finset.ne_of_mem_erase hs).symm
          simp [hij, his]
        rw [hother_s, add_zero]
        simp [hgt.2, hgt.1, hij]
      · simp only [hlt, hgt, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
        by_cases hc : 0 < r.val ∧ r.val < s.val ∧ ((i = r ∧ j = s) ∨ (i = s ∧ j = r))
        · rcases hc.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · subst h1; subst h2; exact False.elim (hlt ⟨hc.2.1, hc.1⟩)
          · subst h1; subst h2; exact False.elim (hgt ⟨hc.2.1, hc.1⟩)
        · rw [ite_eq_right_iff.mpr (fun hy ↦ False.elim (hc hy))]

private lemma meanFieldGamma_offDiag_eq_mul {N : ℕ} (ε : ℝ) {a b : Fin N} (hab : a ≠ b) :
    meanFieldGamma ε a b =
      (if a.val ≠ 0 ∧ b.val ≠ 0 then if a.val < b.val then (-1 : ℤ) else 1 else 0 : ℤ) * ε := by
  have hne : a.val ≠ b.val := fun hv ↦ hab (Fin.ext hv)
  simp only [meanFieldGamma_apply, hab, ↓reduceIte]
  by_cases ha : a.val = 0
  · simp [ha]
  · by_cases hb : b.val = 0
    · simp [hb]
    · have ha0 : 0 < a.val := Nat.pos_of_ne_zero ha
      have hb0 : 0 < b.val := Nat.pos_of_ne_zero hb
      by_cases hlt : a.val < b.val
      · simp [ha, hb, ha0, hlt]
      · have hgt : b.val < a.val := by omega
        simp [ha, hb, hlt, hgt, hb0]

/-- First-order orthogonality of $\boldsymbol\Gamma^{\mathrm{MF}}(\varepsilon)$
(`Results: Mean-field theory`, lines 273–275): every entry of
$\boldsymbol\Gamma^{\mathrm{MF}}(\varepsilon)
(\boldsymbol\Gamma^{\mathrm{MF}}(\varepsilon))^{\mathrm T} - \mathbf{I}$
is an integer multiple of $\varepsilon^2$. -/
theorem meanFieldGamma_orthogonal_firstOrder {N : ℕ} (ε : ℝ) (i j : Fin N) :
    ∃ c : ℤ,
      ((meanFieldGamma ε * (meanFieldGamma ε)ᵀ - (1 : Matrix (Fin N) (Fin N) ℝ)) :
        Matrix (Fin N) (Fin N) ℝ) i j = (c : ℝ) * ε ^ 2 := by
  let coeff : Fin N → Fin N → ℤ := fun a b ↦
    if a.val ≠ 0 ∧ b.val ≠ 0 then if a.val < b.val then -1 else 1 else 0
  have hprod : ∀ {a b : Fin N}, a ≠ b →
      meanFieldGamma ε a b = (coeff a b : ℝ) * ε := fun hab ↦
    meanFieldGamma_offDiag_eq_mul ε hab
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hii : meanFieldGamma ε i i = 1 := by simp
    rw [hii, one_mul, add_sub_cancel_left]
    refine ⟨∑ k ∈ Finset.univ.erase i, coeff i k * coeff i k, ?_⟩
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
    rw [hprod hik]
    ring
  · simp only [hij, ↓reduceIte, sub_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have hlin :
        meanFieldGamma ε i i * meanFieldGamma ε j i +
          meanFieldGamma ε i j * meanFieldGamma ε j j = 0 := by
      have hii : meanFieldGamma ε i i = 1 := by simp
      have hjj : meanFieldGamma ε j j = 1 := by simp
      rw [hii, hjj, one_mul, mul_one, hprod (Ne.symm hij), hprod hij]
      have hne : i.val ≠ j.val := fun hv ↦ hij (Fin.ext hv)
      have hanti : coeff j i + coeff i j = 0 := by
        dsimp [coeff]
        by_cases hi0 : i.val = 0
        · simp [hi0]
        · by_cases hj0 : j.val = 0
          · simp [hj0]
          · by_cases hlt : i.val < j.val
            · have hgt : ¬ j.val < i.val := by omega
              simp [hi0, hj0, hlt, hgt]
            · have hgt : j.val < i.val := by omega
              simp [hi0, hj0, hlt, hgt]
      calc
        (coeff j i : ℝ) * ε + (coeff i j : ℝ) * ε = ((coeff j i + coeff i j : ℤ) : ℝ) * ε := by
          push_cast; ring
        _ = 0 := by rw [hanti, Int.cast_zero, zero_mul]
    refine ⟨∑ k ∈ (Finset.univ.erase i).erase j, coeff i k * coeff j k, ?_⟩
    have hrearr :
        meanFieldGamma ε i i * meanFieldGamma ε j i +
          (meanFieldGamma ε i j * meanFieldGamma ε j j +
            ∑ k ∈ (Finset.univ.erase i).erase j, meanFieldGamma ε i k * meanFieldGamma ε j k) =
        (meanFieldGamma ε i i * meanFieldGamma ε j i +
          meanFieldGamma ε i j * meanFieldGamma ε j j) +
          ∑ k ∈ (Finset.univ.erase i).erase j, meanFieldGamma ε i k * meanFieldGamma ε j k := by
      ring
    rw [hrearr, hlin, zero_add]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
    have hik : i ≠ k := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm
    rw [hprod hik, hprod hjk]
    ring

/-- Exact evaluation of the dynamical distance functional on
$\boldsymbol\Gamma^{\mathrm{MF}}(\varepsilon)$ (`Results: Mean-field theory`, line 284):
$\sum_{i \neq 0} \left( \left(\sum_{j \neq 0} (\Gamma^{\mathrm{MF}}_{i,j})^2\right) -
(\Gamma^{\mathrm{MF}}_{i,i})^2 \right) = (N - 1)(N - 2)\varepsilon^2$. -/
theorem dynamicalDistanceFunc_meanFieldGamma {N : ℕ} (hN2 : 2 ≤ N) (ε : ℝ) :
    dynamicalDistanceFunc (meanFieldGamma (N := N) ε) =
      ((N : ℝ) - 1) * ((N : ℝ) - 2) * ε ^ 2 := by
  rw [dynamicalDistanceFunc_eq_sum_offDiag]
  have hentry : ∀ i j : Fin N,
      (if i.val ≠ 0 ∧ j.val ≠ 0 ∧ i ≠ j then meanFieldGamma ε i j ^ 2 else 0) =
        (if i.val ≠ 0 ∧ j.val ≠ 0 ∧ i ≠ j then (1 : ℝ) else 0) * ε ^ 2 := by
    intro i j
    by_cases h : i.val ≠ 0 ∧ j.val ≠ 0 ∧ i ≠ j
    · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h)),
        ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h)), one_mul, meanFieldGamma_apply,
        ite_eq_right_iff.mpr (fun hy ↦ False.elim (h.2.2 hy))]
      have hne : i.val ≠ j.val := fun hv ↦ h.2.2 (Fin.ext hv)
      by_cases hlt : i.val < j.val
      · have h0 : 0 < i.val := Nat.pos_of_ne_zero h.1
        simp [hlt, h0]
      · have hgt : j.val < i.val := by omega
        have h0 : 0 < j.val := Nat.pos_of_ne_zero h.2.1
        simp [hlt, hgt, h0]
    · simp [h]
  simp_rw [hentry, ← Finset.sum_mul]
  congr 1
  have hN : 0 < N := by omega
  rw [← Finset.add_sum_erase Finset.univ
    (fun i ↦ ∑ j : Fin N, if i.val ≠ 0 ∧ j.val ≠ 0 ∧ i ≠ j then (1 : ℝ) else 0)
    (Finset.mem_univ ⟨0, hN⟩)]
  simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero, zero_add]
  have hrow : ∀ i ∈ Finset.univ.erase ⟨0, hN⟩,
      (∑ j : Fin N, if i.val ≠ 0 ∧ j.val ≠ 0 ∧ i ≠ j then (1 : ℝ) else 0) = (N : ℝ) - 2 := by
    intro i hi
    have hi_ne : i ≠ ⟨0, hN⟩ := Finset.ne_of_mem_erase hi
    have hiv : i.val ≠ 0 := fun hv ↦ hi_ne (Fin.ext hv)
    rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ if i.val ≠ 0 ∧ j.val ≠ 0 ∧ i ≠ j then (1 : ℝ) else 0)
      (Finset.mem_univ ⟨0, hN⟩)]
    simp only [ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte, zero_add]
    have hi_mem : i ∈ Finset.univ.erase ⟨0, hN⟩ := Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase ⟨0, hN⟩)
      (fun j ↦ if i.val ≠ 0 ∧ j.val ≠ 0 ∧ i ≠ j then (1 : ℝ) else 0)
      hi_mem]
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add]
    have hrest :
        (∑ j ∈ (Finset.univ.erase ⟨0, hN⟩).erase i,
          if i.val ≠ 0 ∧ j.val ≠ 0 ∧ i ≠ j then (1 : ℝ) else 0) =
        ∑ _j ∈ (Finset.univ.erase ⟨0, hN⟩).erase i, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hj0 : j ≠ ⟨0, hN⟩ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      have hjv : j.val ≠ 0 := fun hv ↦ hj0 (Fin.ext hv)
      simp [hiv, hjv, hij]
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem hi_mem,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul, mul_one]
    have hsub : N - 1 - 1 = N - 2 := by omega
    rw [hsub, Nat.cast_sub hN2]
    norm_num
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]

/-- Mean-field rotation angle $\varepsilon^{(\alpha)} = \sqrt{\ell_{\alpha,0} / ((N - 1)(N - 2))}$
(`Eq. \eqref{epsi}`, lines 289–291). -/
@[expose] noncomputable def meanFieldAngle {N : ℕ} (ell : ℝ) : ℝ :=
  Real.sqrt (ell / (((N : ℝ) - 1) * ((N : ℝ) - 2)))

lemma meanFieldAngle_def {N : ℕ} (ell : ℝ) :
    meanFieldAngle (N := N) ell = Real.sqrt (ell / (((N : ℝ) - 1) * ((N : ℝ) - 2))) :=
  rfl

/-- Calibration theorem (`Eq. \eqref{epsi}`): for $N \ge 3$ and $\ell \ge 0$, setting
$\varepsilon = \sqrt{\ell / ((N - 1)(N - 2))}$ matches the dynamical distance functional
$\mathrm{dynamicalDistanceFunc}(\boldsymbol\Gamma^{\mathrm{MF}}(\varepsilon)) = \ell$. -/
theorem dynamicalDistanceFunc_meanFieldGamma_calibrated {N : ℕ} (hN3 : 3 ≤ N)
    {ell : ℝ} (hell : 0 ≤ ell) :
    dynamicalDistanceFunc (meanFieldGamma (N := N) (meanFieldAngle (N := N) ell)) = ell := by
  have hN2 : 2 ≤ N := by omega
  have h1 : 0 < (N : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN3
    linarith
  have h2 : 0 < (N : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN3
    linarith
  have hden : 0 < ((N : ℝ) - 1) * ((N : ℝ) - 2) := mul_pos h1 h2
  rw [dynamicalDistanceFunc_meanFieldGamma hN2, meanFieldAngle,
    Real.sq_sqrt (div_nonneg hell hden.le), mul_div_cancel₀ _ hden.ne']

/-- Scaling identity in terms of the normalized dynamical distance
$\tilde{\ell} = \ell / (N - 1)$ (`Discussion`, lines 463–465):
$\varepsilon^{(\alpha)} = \sqrt{\tilde{\ell}_{\alpha,0} / (N - 2)}$. -/
theorem meanFieldAngle_eq_sqrt_normalized {N : ℕ} (ell : ℝ) :
    meanFieldAngle (N := N) ell = Real.sqrt ((ell / ((N : ℝ) - 1)) / ((N : ℝ) - 2)) := by
  simp only [meanFieldAngle, div_div]

/-- For $N \ge 3$ and $\ell \ge 0$, the mean-field angle $\varepsilon^{(\alpha)}$ vanishes if and
only if the dynamical distance $\ell$ vanishes. -/
theorem meanFieldAngle_zero_iff {N : ℕ} (hN3 : 3 ≤ N) {ell : ℝ} (hell : 0 ≤ ell) :
    meanFieldAngle (N := N) ell = 0 ↔ ell = 0 := by
  have h1 : 0 < (N : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN3
    linarith
  have h2 : 0 < (N : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN3
    linarith
  have hden : 0 < ((N : ℝ) - 1) * ((N : ℝ) - 2) := mul_pos h1 h2
  rw [meanFieldAngle, Real.sqrt_eq_zero (div_nonneg hell hden.le), div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact False.elim (hden.ne' h)
  · intro h
    exact Or.inl h

/-- Each generator increment $\mathbf{R}^{(r,s)}(\varepsilon) - \mathbf{I}$ ($r \neq s$) is
skew-symmetric (`QIsynch.tex:241-244`, Lie algebra $\mathfrak{so}(N)$). -/
theorem planarRotation_sub_one_transpose {N : ℕ} {r s : Fin N} (hrs : r ≠ s) (ε : ℝ) :
    (planarRotation r s ε - 1)ᵀ = -(planarRotation r s ε - 1) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply, planarRotation_apply,
    Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, sub_zero]
    by_cases h1 : j = r ∧ i = s
    · rcases h1 with ⟨rfl, rfl⟩
      simp [hij, hji]
    · by_cases h2 : j = s ∧ i = r
      · rcases h2 with ⟨rfl, rfl⟩
        simp [hij, hji]
      · have h1' : ¬ (i = r ∧ j = s) := fun h ↦ h2 ⟨h.2, h.1⟩
        have h2' : ¬ (i = s ∧ j = r) := fun h ↦ h1 ⟨h.2, h.1⟩
        simp [h1, h2, h1', h2']

/-- The mean-field perturbation $\boldsymbol\Gamma^{\mathrm{MF}}(\varepsilon) - \mathbf{I}$ is
skew-symmetric (`QIsynch.tex:241-244`, Lie algebra $\mathfrak{so}(N)$). -/
theorem meanFieldGamma_sub_one_transpose {N : ℕ} (ε : ℝ) :
    (meanFieldGamma (N := N) ε - 1)ᵀ = -(meanFieldGamma (N := N) ε - 1) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply, meanFieldGamma_apply,
    Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, sub_zero]
    split_ifs <;> first | omega | ring

/-- Mean-field-equivalent eigenvector matrix $\mathbf{V}^{(\alpha),\mathrm{MF}} =
\mathbf{V}^{(0)} (\boldsymbol\Gamma^{(\alpha),\mathrm{MF}})^{\mathrm T}$
(`QIsynch.tex:275-281`). -/
def meanFieldEigenvectorMatrix {N : ℕ} (V₀ : Matrix (Fin N) (Fin N) ℝ) (ε : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  V₀ * (meanFieldGamma ε)ᵀ

lemma meanFieldEigenvectorMatrix_def {N : ℕ} (V₀ : Matrix (Fin N) (Fin N) ℝ) (ε : ℝ) :
    meanFieldEigenvectorMatrix V₀ ε = V₀ * (meanFieldGamma ε)ᵀ := by
  rfl

/-- Mean-field-equivalent symmetric Laplacian $\mathbf{L}^{(\alpha),\mathrm{MF}} =
\mathbf{V}^{(\alpha),\mathrm{MF}} \mathrm{diag}(\boldsymbol\lambda^{(\alpha)})
(\mathbf{V}^{(\alpha),\mathrm{MF}})^{\mathrm T}$ (`QIsynch.tex:275-281`). -/
def meanFieldLaplacian {N : ℕ} (V₀ : Matrix (Fin N) (Fin N) ℝ) (lamα : Fin N → ℝ) (ε : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  meanFieldEigenvectorMatrix V₀ ε * Matrix.diagonal lamα * (meanFieldEigenvectorMatrix V₀ ε)ᵀ

lemma meanFieldLaplacian_def {N : ℕ} (V₀ : Matrix (Fin N) (Fin N) ℝ) (lamα : Fin N → ℝ)
    (ε : ℝ) :
    meanFieldLaplacian V₀ lamα ε =
      meanFieldEigenvectorMatrix V₀ ε * Matrix.diagonal lamα *
        (meanFieldEigenvectorMatrix V₀ ε)ᵀ := by
  rfl

/-- The mean-field-equivalent Laplacian $\mathbf{L}^{(\alpha),\mathrm{MF}}$ is always
symmetric (`QIsynch.tex:275-281`). -/
theorem meanFieldLaplacian_isSymm {N : ℕ} (V₀ : Matrix (Fin N) (Fin N) ℝ)
    (lamα : Fin N → ℝ) (ε : ℝ) :
    (meanFieldLaplacian V₀ lamα ε).IsSymm := by
  rw [Matrix.IsSymm, meanFieldLaplacian_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

end

end Papers.arxiv_2203_01673
