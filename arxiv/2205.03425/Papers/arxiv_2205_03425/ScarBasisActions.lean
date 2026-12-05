module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Zhang, Giuseppe Mussardo, "Hidden
   Bethe states in a partially integrable model", arXiv:2205.03425 (v1),
   https://arxiv.org/abs/2205.03425v1, DOI: https://doi.org/10.1103/PhysRevB.106.134420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03425.AntisymmetricBasis
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Bond Actions and Subspace Invariance on the Maximally Antisymmetrized Basis

Formalization of the nearest-neighbor transposition and diagonal anisotropy bond actions
`\eqref{eq:P}` and wrap-around boundary sign laws on `scarBasisKet`, together with invariance of
`scarSubspace colors` under all bond operators and the Hamiltonian `hamiltonian L N Δ` under
standard Lean axioms.

## Main declarations

- **Diagonal anisotropy actions**: `anisotropyOp_scarBasisKet_of_not_and`,
  `anisotropyOp_scarBasisKet_of_notMem_left`, `anisotropyOp_scarBasisKet_of_notMem_right`,
  `anisotropyOp_scarBasisKet_of_mem_of_mem`.
- **Site hopping and wrap-around configurations**: `stepRightConfig`, `stepRightConfig_apply`,
  `stepLeftConfig`, `stepLeftConfig_apply`, `wrapRightConfig`, `wrapLeftConfig`.
- **Transposition bond actions and invariance**: `transpositionOp_scarBasisKet_of_mem_of_mem`,
  `transpositionOp_scarBasisKet_of_notMem_of_notMem`, `transpositionOp_scarBasisKet_stepRight`,
  `transpositionOp_scarBasisKet_stepLeft`, `transpositionOp_scarBasisKet_wrapRight`,
  `transpositionOp_scarBasisKet_wrapLeft`, `transpositionOp_scarBasisKet`,
  `transpositionOp_mapsTo_scarSubspace`, `anisotropyOp_mapsTo_scarSubspace`,
  `hamiltonian_mapsTo_scarSubspace`.

## Source correspondence

- Source: `AFMXXZPRB2nd.tex` (`arXiv:2205.03425v1`),
  Section III.A (`\eqref{eq:P}`, `\eqref{eq:apbc}`, lines 144–158).

## Formalization notes

On the periodic wrap-around bond $(L, 1)$, `transpositionOp_scarBasisKet_wrapRight` gives
$P_{L,1} |i_1, \dots, i_{n-1}, L\rangle = (-1)^n |1, i_1, \dots, i_{n-1}\rangle$, so the ghost
state $|i_1, \dots, i_{n-1}, L+1\rangle$ required by
$P_{j,j+1} |\dots, j\rangle = -|\dots, j+1\rangle$ has prefactor $(-1)^{n-1}$ rather than the
$(-1)^L$ prefactor printed in `\eqref{eq:apbc}` (line 156) when $(-1)^{n-1} \neq (-1)^L$.
-/

public section

namespace Papers.arxiv_2205_03425

private def finCastOrderIso {a b : ℕ} (h : a = b) : Fin a ≃o Fin b where
  toEquiv := finCongr h
  map_rel_iff' := Iff.rfl

/-- Diagonal anisotropy vanishes on `scarBasisKet colors I` unless both endpoints of bond
$(j, j + 1)$ belong to `Set.range I`. -/
theorem anisotropyOp_scarBasisKet_of_not_and {L N n : ℕ} [NeZero L] (hL : 2 ≤ L)
    (colors : Fin ((L - n) + 1) ↪ Fin N) (I : SiteConfig L n) {j : Fin L}
    (h : ¬ (j ∈ Set.range I ∧ j + 1 ∈ Set.range I)) :
    anisotropyOp L N j (scarBasisKet colors I) = 0 := by
  rw [scarBasisKet_def, map_sum]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [map_smul, anisotropyOp_basisKet]
  have hne : scarConfig colors I σ j ≠ scarConfig colors I σ (j + 1) := by
    intro heq
    apply h
    by_cases hj : j ∈ Set.range I
    · have hc0 : scarConfig colors I σ j = colors 0 :=
        (scarConfig_eq_zero_iff colors I σ j).mpr hj
      exact ⟨hj, (scarConfig_eq_zero_iff colors I σ (j + 1)).mp (heq.symm.trans hc0)⟩
    · by_cases hj1 : j + 1 ∈ Set.range I
      · have hc0 : scarConfig colors I σ (j + 1) = colors 0 :=
          (scarConfig_eq_zero_iff colors I σ (j + 1)).mpr hj1
        exact False.elim (hj ((scarConfig_eq_zero_iff colors I σ j).mp (heq.trans hc0)))
      · have hc : j ∈ complSites I := mem_complSites_iff.mpr hj
        have hc1 : j + 1 ∈ complSites I := mem_complSites_iff.mpr hj1
        rw [scarConfig_apply_mem_complSites colors I σ hc,
          scarConfig_apply_mem_complSites colors I σ hc1] at heq
        simp only [colors.apply_eq_iff_eq, Fin.succ_inj, σ.injective.eq_iff] at heq
        have hsub : (⟨j, hc⟩ : complSites I) = ⟨j + 1, hc1⟩ := (complSiteIso I).symm.injective heq
        exact False.elim (fin_ne_add_one_of_two_le hL j (congrArg Subtype.val hsub))
  simp [hne]

/-- Diagonal anisotropy vanishes when the left endpoint $j$ is unoccupied by `I`. -/
theorem anisotropyOp_scarBasisKet_of_notMem_left {L N n : ℕ} [NeZero L] (hL : 2 ≤ L)
    (colors : Fin ((L - n) + 1) ↪ Fin N) (I : SiteConfig L n) {j : Fin L}
    (hj : j ∉ Set.range I) :
    anisotropyOp L N j (scarBasisKet colors I) = 0 :=
  anisotropyOp_scarBasisKet_of_not_and hL colors I fun h ↦ hj h.1

/-- Diagonal anisotropy vanishes when the right endpoint $j + 1$ is unoccupied by `I`. -/
theorem anisotropyOp_scarBasisKet_of_notMem_right {L N n : ℕ} [NeZero L] (hL : 2 ≤ L)
    (colors : Fin ((L - n) + 1) ↪ Fin N) (I : SiteConfig L n) {j : Fin L}
    (hj1 : j + 1 ∉ Set.range I) :
    anisotropyOp L N j (scarBasisKet colors I) = 0 :=
  anisotropyOp_scarBasisKet_of_not_and hL colors I fun h ↦ hj1 h.2

/-- Diagonal anisotropy fixes `scarBasisKet colors I` when both endpoints of bond $(j, j + 1)$
are occupied by `I`. -/
theorem anisotropyOp_scarBasisKet_of_mem_of_mem {L N n : ℕ} [NeZero L]
    (colors : Fin ((L - n) + 1) ↪ Fin N) (I : SiteConfig L n) {j : Fin L}
    (hj : j ∈ Set.range I) (hj1 : j + 1 ∈ Set.range I) :
    anisotropyOp L N j (scarBasisKet colors I) = scarBasisKet colors I := by
  conv_lhs => rw [scarBasisKet_def]
  rw [map_sum, scarBasisKet_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have heq : scarConfig colors I σ j = scarConfig colors I σ (j + 1) := by
    rw [(scarConfig_eq_zero_iff colors I σ j).mpr hj,
      (scarConfig_eq_zero_iff colors I σ (j + 1)).mpr hj1]
  rw [map_smul, anisotropyOp_basisKet, ite_eq_left heq]

/-- Nearest-neighbor transposition fixes `scarBasisKet colors I` (`+1` eigenvalue in `\eqref{eq:P}`)
when both sites $j$ and $j + 1$ are occupied by the repeated species. -/
theorem transpositionOp_scarBasisKet_of_mem_of_mem {L N n : ℕ} [NeZero L]
    (colors : Fin ((L - n) + 1) ↪ Fin N) (I : SiteConfig L n) {j : Fin L}
    (hj : j ∈ Set.range I) (hj1 : j + 1 ∈ Set.range I) :
    transpositionOp L N j (scarBasisKet colors I) = scarBasisKet colors I := by
  conv_lhs => rw [scarBasisKet_def]
  rw [map_sum]
  simp_rw [map_smul, transpositionOp_basisKet]
  rw [sum_scarConfig_comp_perm colors I I (Equiv.swap j (j + 1)) 1]
  · simp [scarSign_mul_self]
  · intro x
    simp only [mem_complSites_iff]
    rcases eq_or_ne x j with rfl | hxj
    · simp [hj, hj1]
    · rcases eq_or_ne x (j + 1) with rfl | hxj1
      · simp [hj, hj1]
      · rw [Equiv.swap_apply_of_ne_of_ne hxj hxj1]
  · intro k
    have hk : (complSiteIso I k : Fin L) ∉ Set.range I :=
      mem_complSites_iff.mp (complSiteIso I k).2
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hk (h ▸ hj)) (fun h ↦ hk (h ▸ hj1))

/-- Nearest-neighbor transposition negates `scarBasisKet colors I` (`-1` eigenvalue in
`\eqref{eq:P}`) on every bond $(j, j + 1)$ (interior or periodic wrap-around) where neither site
is occupied by the repeated species. -/
theorem transpositionOp_scarBasisKet_of_notMem_of_notMem {L N n : ℕ} [NeZero L] (hL : 2 ≤ L)
    (colors : Fin ((L - n) + 1) ↪ Fin N) (I : SiteConfig L n) {j : Fin L}
    (hj : j ∉ Set.range I) (hj1 : j + 1 ∉ Set.range I) :
    transpositionOp L N j (scarBasisKet colors I) = -scarBasisKet colors I := by
  have hc : j ∈ complSites I := mem_complSites_iff.mpr hj
  have hc1 : j + 1 ∈ complSites I := mem_complSites_iff.mpr hj1
  let k₁ := (complSiteIso I).symm ⟨j, hc⟩
  let k₂ := (complSiteIso I).symm ⟨j + 1, hc1⟩
  have hk12 : k₁ ≠ k₂ := fun h ↦
    fin_ne_add_one_of_two_le hL j
      (congrArg Subtype.val ((complSiteIso I).symm.injective h))
  conv_lhs => rw [scarBasisKet_def]
  rw [map_sum]
  simp_rw [map_smul, transpositionOp_basisKet]
  rw [sum_scarConfig_comp_perm colors I I (Equiv.swap j (j + 1)) (Equiv.swap k₁ k₂)]
  · rw [Equiv.Perm.sign_swap hk12, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul, neg_mul, scarSign_mul_self, neg_one_smul]
  · intro x
    simp only [mem_complSites_iff]
    rcases eq_or_ne x j with rfl | hxj
    · simp [hj, hj1]
    · rcases eq_or_ne x (j + 1) with rfl | hxj1
      · simp [hj, hj1]
      · rw [Equiv.swap_apply_of_ne_of_ne hxj hxj1]
  · intro k
    have hk₁ : (complSiteIso I k₁ : Fin L) = j :=
      congrArg Subtype.val ((complSiteIso I).apply_symm_apply ⟨j, hc⟩)
    have hk₂ : (complSiteIso I k₂ : Fin L) = j + 1 :=
      congrArg Subtype.val ((complSiteIso I).apply_symm_apply ⟨j + 1, hc1⟩)
    rcases eq_or_ne k k₁ with rfl | hne1
    · simp [hk₁, hk₂]
    · rcases eq_or_ne k k₂ with rfl | hne2
      · simp [hk₁, hk₂]
      · have hne_j : (complSiteIso I k : Fin L) ≠ j := fun h ↦
          hne1 ((complSiteIso I).injective (Subtype.ext (h.trans hk₁.symm)))
        have hne_j1 : (complSiteIso I k : Fin L) ≠ j + 1 := fun h ↦
          hne2 ((complSiteIso I).injective (Subtype.ext (h.trans hk₂.symm)))
        rw [Equiv.swap_apply_of_ne_of_ne hne_j hne_j1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- Configuration obtained by hopping the $a$-th particle right from $I(a)$ to $I(a) + 1$ on an
interior bond $(I(a) : \mathbb{N}) + 1 < L$ when $I(a) + 1 \notin \mathrm{range}\, I$. -/
def stepRightConfig {L n : ℕ} [NeZero L] (I : SiteConfig L n) (a : Fin n)
    (_hj : (I a : ℕ) + 1 < L) (_hnot : I a + 1 ∉ Set.range I) : SiteConfig L n :=
  bondSwapConfig (I a) I

@[simp]
theorem stepRightConfig_apply {L n : ℕ} [NeZero L] (I : SiteConfig L n) (a : Fin n)
    (hj : (I a : ℕ) + 1 < L) (hnot : I a + 1 ∉ Set.range I) (b : Fin n) :
    stepRightConfig I a hj hnot b = if b = a then I a + 1 else I b := by
  have hval : ((I a + 1 : Fin L) : ℕ) = (I a : ℕ) + 1 := Fin.val_add_one_of_lt' hj
  have hstrict : StrictMono (fun b : Fin n ↦ if b = a then I a + 1 else I b) := by
    intro b₁ b₂ hb
    have hlt : (I b₁ : ℕ) < (I b₂ : ℕ) := I.strictMono hb
    by_cases h1 : b₁ = a <;> by_cases h2 : b₂ = a
    · exact False.elim (ne_of_lt hb (h1.trans h2.symm))
    · subst h1
      have hne : (I b₁ : ℕ) + 1 ≠ (I b₂ : ℕ) := fun he ↦
        hnot ⟨b₂, Fin.ext (hval.trans he).symm⟩
      simp only [↓reduceIte, h2, Fin.lt_def, hval]
      omega
    · subst h2
      simp only [h1, ↓reduceIte, Fin.lt_def, hval]
      omega
    · simp only [h1, h2, ↓reduceIte]
      exact hlt
  let fEmb : SiteConfig L n := OrderEmbedding.ofStrictMono _ hstrict
  have heq : fEmb = stepRightConfig I a hj hnot := by
    change fEmb = bondSwapConfig (I a) I
    rw [siteConfig_eq_iff_image_eq]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, ← Set.mem_range,
      mem_range_bondSwapConfig_iff]
    constructor
    · rintro ⟨c, rfl⟩
      rcases eq_or_ne c a with rfl | hc
      · simp [fEmb]
      · refine ⟨c, ?_⟩
        simp only [fEmb, OrderEmbedding.coe_ofStrictMono, ite_eq_right hc]
        exact (Equiv.swap_apply_of_ne_of_ne (fun h ↦ hc (I.injective h))
          (fun h ↦ hnot ⟨c, h⟩)).symm
    · rintro ⟨c, hc⟩
      rcases eq_or_ne c a with rfl | hca
      · refine ⟨c, ?_⟩
        simp only [fEmb, OrderEmbedding.coe_ofStrictMono, ↓reduceIte]
        have hx := congrArg (Equiv.swap (I c) (I c + 1)) hc
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_self] at hx
        exact hx
      · refine ⟨c, ?_⟩
        simp only [fEmb, OrderEmbedding.coe_ofStrictMono, ite_eq_right hca]
        have hne1 : I c ≠ I a := fun h ↦ hca (I.injective h)
        have hne2 : I c ≠ I a + 1 := fun h ↦ hnot ⟨c, h⟩
        have hx := congrArg (Equiv.swap (I a) (I a + 1)) hc
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_self] at hx
        exact hx
  exact congrArg (fun K : SiteConfig L n ↦ K b) heq.symm

/-- Interior single-particle step right (`\eqref{eq:P}`, middle case):
$P_{i_a, i_a + 1} |i_1, \dots, i_a, \dots, i_n\rangle =
-|i_1, \dots, i_a + 1, \dots, i_n\rangle$. -/
theorem transpositionOp_scarBasisKet_stepRight {L N n : ℕ} [NeZero L]
    (colors : Fin ((L - n) + 1) ↪ Fin N) (I : SiteConfig L n) (a : Fin n)
    (hj : (I a : ℕ) + 1 < L) (hnot : I a + 1 ∉ Set.range I) :
    transpositionOp L N (I a) (scarBasisKet colors I) =
      -scarBasisKet colors (stepRightConfig I a hj hnot) := by
  set J := stepRightConfig I a hj hnot
  have hval : ((I a + 1 : Fin L) : ℕ) = (I a : ℕ) + 1 := Fin.val_add_one_of_lt' hj
  conv_lhs => rw [scarBasisKet_def]
  rw [map_sum]
  simp_rw [map_smul, transpositionOp_basisKet]
  rw [sum_scarConfig_comp_perm colors I J (Equiv.swap (I a) (I a + 1)) 1]
  · have hsum : (∑ b : Fin n, ((J b : ℕ) + 1)) = (∑ b : Fin n, ((I b : ℕ) + 1)) + 1 := by
      have hdiff : ∀ b : Fin n,
          ((J b : ℕ) + 1) = ((I b : ℕ) + 1) + if b = a then 1 else 0 := by
        intro b
        rw [stepRightConfig_apply]
        split_ifs with hba
        · subst hba; rw [hval]
        · omega
      simp_rw [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hsign : scarSign J = -scarSign I := by
      rw [scarSign_def, scarSign_def, hsum, pow_add, pow_one]; ring
    simp [hsign, scarSign_mul_self]
  · intro x
    simp only [mem_complSites_iff]
    change (Equiv.swap (I a) (I a + 1) x) ∉ Set.range I ↔ x ∉ Set.range (bondSwapConfig (I a) I)
    rw [mem_range_bondSwapConfig_iff]
  · have hiso : (fun k : Fin (L - n) ↦ Equiv.swap (I a) (I a + 1) (complSiteIso J k)) =
        (fun k : Fin (L - n) ↦ (complSiteIso I k : Fin L)) := by
      have hcoeI : (fun k : Fin (L - n) ↦ (complSiteIso I k : Fin L)) =
          (complSites I).orderEmbOfFin (card_complSites I) :=
        funext fun k ↦ coe_complSiteIso_apply I k
      rw [hcoeI]
      refine Finset.orderEmbOfFin_unique (card_complSites I) (fun k ↦ ?_) (fun k₁ k₂ hk ↦ ?_)
      · have hkJ : (complSiteIso J k : Fin L) ∉ Set.range J :=
          mem_complSites_iff.mp (complSiteIso J k).2
        rw [mem_complSites_iff]
        change (complSiteIso J k : Fin L) ∉ Set.range (bondSwapConfig (I a) I) at hkJ
        rwa [mem_range_bondSwapConfig_iff] at hkJ
      · set x₁ : Fin L := (complSiteIso J k₁ : Fin L)
        set x₂ : Fin L := (complSiteIso J k₂ : Fin L)
        have hlt : (x₁ : ℕ) < (x₂ : ℕ) := (complSiteIso J).strictMono hk
        have hx₁_ne : x₁ ≠ I a + 1 := fun h ↦ by
          have hm : x₁ ∉ Set.range J := mem_complSites_iff.mp (complSiteIso J k₁).2
          exact hm ⟨a, by simp [J, h]⟩
        have hx₂_ne : x₂ ≠ I a + 1 := fun h ↦ by
          have hm : x₂ ∉ Set.range J := mem_complSites_iff.mp (complSiteIso J k₂).2
          exact hm ⟨a, by simp [J, h]⟩
        simp only [Fin.lt_def]
        rcases eq_or_ne x₁ (I a) with hx₁ | hx₁
        · have hx₂_ia : x₂ ≠ I a := fun h ↦ by rw [hx₁, h] at hlt; exact lt_irrefl _ hlt
          rw [hx₁, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hx₂_ia hx₂_ne, hval]
          have hne_val : (I a : ℕ) + 1 ≠ (x₂ : ℕ) := fun h ↦
            hx₂_ne (Fin.ext (h.symm.trans hval.symm))
          rw [hx₁] at hlt; omega
        · rcases eq_or_ne x₂ (I a) with hx₂ | hx₂
          · rw [Equiv.swap_apply_of_ne_of_ne hx₁ hx₁_ne, hx₂, Equiv.swap_apply_left, hval]
            rw [hx₂] at hlt; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hx₁ hx₁_ne,
              Equiv.swap_apply_of_ne_of_ne hx₂ hx₂_ne]
            exact hlt
    intro k
    simpa using congrFun hiso k

/-- Configuration obtained by hopping the $a$-th particle left from $I(a) = j + 1$ to $j$ on an
interior bond $(j : \mathbb{N}) + 1 < L$ when $j \notin \mathrm{range}\, I$. -/
def stepLeftConfig {L n : ℕ} [NeZero L] (I : SiteConfig L n) (j : Fin L) (_a : Fin n)
    (_hj : (j : ℕ) + 1 < L) (_hnot : j ∉ Set.range I) (_hIa : I _a = j + 1) : SiteConfig L n :=
  bondSwapConfig j I

@[simp]
theorem stepLeftConfig_apply {L n : ℕ} [NeZero L] (I : SiteConfig L n) (j : Fin L) (a : Fin n)
    (hj : (j : ℕ) + 1 < L) (hnot : j ∉ Set.range I) (hIa : I a = j + 1) (b : Fin n) :
    stepLeftConfig I j a hj hnot hIa b = if b = a then j else I b := by
  have hj1 : ((j + 1 : Fin L) : ℕ) = (j : ℕ) + 1 := Fin.val_add_one_of_lt' hj
  have hstrict : StrictMono (fun b : Fin n ↦ if b = a then j else I b) := by
    intro b₁ b₂ hb
    have hlt : (I b₁ : ℕ) < (I b₂ : ℕ) := I.strictMono hb
    by_cases h1 : b₁ = a <;> by_cases h2 : b₂ = a
    · exact False.elim (ne_of_lt hb (h1.trans h2.symm))
    · subst h1; simp only [↓reduceIte, h2, Fin.lt_def]; rw [hIa, hj1] at hlt; omega
    · subst h2
      have hne : (I b₁ : ℕ) ≠ (j : ℕ) := fun he ↦ hnot ⟨b₁, Fin.ext he⟩
      simp only [h1, ↓reduceIte, Fin.lt_def]; rw [hIa, hj1] at hlt; omega
    · simp only [h1, h2, ↓reduceIte]; exact hlt
  let fEmb : SiteConfig L n := OrderEmbedding.ofStrictMono _ hstrict
  have heq : fEmb = stepLeftConfig I j a hj hnot hIa := by
    change fEmb = bondSwapConfig j I
    rw [siteConfig_eq_iff_image_eq]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, ← Set.mem_range,
      mem_range_bondSwapConfig_iff]
    constructor
    · rintro ⟨c, rfl⟩
      rcases eq_or_ne c a with rfl | hc
      · refine ⟨c, ?_⟩
        simp only [fEmb, OrderEmbedding.coe_ofStrictMono, ↓reduceIte, Equiv.swap_apply_left, hIa]
      · refine ⟨c, ?_⟩
        simp only [fEmb, OrderEmbedding.coe_ofStrictMono, ite_eq_right hc]
        exact (Equiv.swap_apply_of_ne_of_ne (fun h ↦ hnot ⟨c, h⟩)
          (fun h ↦ hc (I.injective (h.trans hIa.symm)))).symm
    · rintro ⟨c, hc⟩
      rcases eq_or_ne c a with rfl | hca
      · refine ⟨c, ?_⟩
        simp only [fEmb, OrderEmbedding.coe_ofStrictMono, ↓reduceIte]
        have hx := congrArg (Equiv.swap j (j + 1)) hc
        rw [hIa, Equiv.swap_apply_right, Equiv.swap_apply_self] at hx
        exact hx
      · refine ⟨c, ?_⟩
        simp only [fEmb, OrderEmbedding.coe_ofStrictMono, ite_eq_right hca]
        have hne1 : I c ≠ j := fun h ↦ hnot ⟨c, h⟩
        have hne2 : I c ≠ j + 1 := fun h ↦ hca (I.injective (h.trans hIa.symm))
        have hx := congrArg (Equiv.swap j (j + 1)) hc
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_self] at hx
        exact hx
  exact congrArg (fun K : SiteConfig L n ↦ K b) heq.symm

/-- Interior single-particle step left:
$P_{j, j+1} |i_1, \dots, j+1, \dots, i_n\rangle = -|i_1, \dots, j, \dots, i_n\rangle$. -/
theorem transpositionOp_scarBasisKet_stepLeft {L N n : ℕ} [NeZero L]
    (colors : Fin ((L - n) + 1) ↪ Fin N) (I : SiteConfig L n) (j : Fin L) (a : Fin n)
    (hj : (j : ℕ) + 1 < L) (hnot : j ∉ Set.range I) (hIa : I a = j + 1) :
    transpositionOp L N j (scarBasisKet colors I) =
      -scarBasisKet colors (stepLeftConfig I j a hj hnot hIa) := by
  set J := stepLeftConfig I j a hj hnot hIa
  have hJa : J a = j := by simp [J]
  have hj' : (J a : ℕ) + 1 < L := hJa ▸ hj
  have hnotJ : J a + 1 ∉ Set.range J := by
    rw [hJa]
    change j + 1 ∉ Set.range (bondSwapConfig j I)
    rw [mem_range_bondSwapConfig_iff, Equiv.swap_apply_right]
    exact hnot
  have hstep := transpositionOp_scarBasisKet_stepRight colors J a hj' hnotJ
  have hback : stepRightConfig J a hj' hnotJ = I := by
    change bondSwapConfig (J a) (bondSwapConfig j I) = I
    rw [hJa, bondSwapConfig_bondSwapConfig]
  rw [hJa, hback] at hstep
  have hinv := congrArg (transpositionOp L N j) hstep
  rw [transpositionOp_def, swapOp_swapOp, map_neg, ← transpositionOp_def] at hinv
  exact neg_eq_iff_eq_neg.mp hinv.symm

/-- Configuration obtained by wrapping a particle from the last site $L - 1$ to site $0$ across
the periodic boundary bond $(L - 1, 0)$. -/
def wrapRightConfig {L n : ℕ} [NeZero L] (I : SiteConfig L n)
    (_hmem : (⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ : Fin L) ∈ Set.range I)
    (_hnot : (0 : Fin L) ∉ Set.range I) : SiteConfig L n :=
  bondSwapConfig ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ I

/-- Periodic wrap-around step right across bond $(L - 1, 0)$:
$P_{L,1} |i_1, \dots, i_{n-1}, L\rangle = (-1)^n |1, i_1, \dots, i_{n-1}\rangle$. -/
theorem transpositionOp_scarBasisKet_wrapRight {L N n : ℕ} [NeZero L]
    (colors : Fin ((L - n) + 1) ↪ Fin N) (I : SiteConfig L n)
    (hmem : (⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ : Fin L) ∈ Set.range I)
    (hnot : (0 : Fin L) ∉ Set.range I) :
    transpositionOp L N ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (scarBasisKet colors I) =
      ((-1 : ℂ) ^ n) • scarBasisKet colors (wrapRightConfig I hmem hnot) := by
  set jLast : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
  have hj1 : jLast + 1 = 0 := fin_last_add_one_eq_zero L
  have hL : 2 ≤ L := by
    by_contra hlt
    have h0 : jLast = 0 := Fin.ext (by change L - 1 = 0; omega)
    exact hnot (h0 ▸ hmem)
  rcases hmem with ⟨aMax, haMax⟩
  cases n with
  | zero => exact Fin.elim0 aMax
  | succ m =>
    have haLast : aMax = Fin.last m := by
      by_contra hne
      have hval := I.strictMono (lt_of_le_of_ne (Fin.le_last aMax) hne)
      have hbound : (I (Fin.last m) : ℕ) < L := (I (Fin.last m)).2
      rw [haMax] at hval; change L - 1 < (I (Fin.last m) : ℕ) at hval; omega
    subst haLast
    set J := wrapRightConfig I ⟨Fin.last m, haMax⟩ hnot
    have hJ_strict : StrictMono
        (Fin.cons (0 : Fin L) (fun c : Fin m ↦ I c.castSucc) : Fin (m + 1) → Fin L) := by
      refine Fin.cases (fun b₂ h ↦ ?_) (fun c₁ b₂ h ↦ ?_)
      · refine Fin.cases (fun h' ↦ False.elim (lt_irrefl _ h')) (fun c₂ _ ↦ ?_) b₂ h
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.lt_def, Fin.val_zero]
        exact Nat.pos_of_ne_zero fun h0 ↦ hnot ⟨c₂.castSucc, Fin.ext h0⟩
      · refine Fin.cases (fun h' ↦ False.elim (Nat.not_lt_zero _ h')) (fun c₂ hlt ↦ ?_) b₂ h
        simp only [Fin.cons_succ]
        exact I.strictMono (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mp hlt))
    have hJ_eq : (Fin.cons (0 : Fin L) (fun c : Fin m ↦ I c.castSucc) : Fin (m + 1) → Fin L) =
        J := by
      let fEmb : SiteConfig L (m + 1) := OrderEmbedding.ofStrictMono _ hJ_strict
      have heq : fEmb = J := by
        change fEmb = bondSwapConfig jLast I
        rw [siteConfig_eq_iff_image_eq]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, ← Set.mem_range,
          mem_range_bondSwapConfig_iff]
        constructor
        · rintro ⟨b, rfl⟩
          refine Fin.cases ?_ (fun c ↦ ?_) b
          · exact ⟨Fin.last m, by simp [fEmb, haMax, hj1]⟩
          · refine ⟨c.castSucc, ?_⟩
            simp only [fEmb, OrderEmbedding.coe_ofStrictMono, Fin.cons_succ]
            have hne1 : I c.castSucc ≠ jLast := fun h ↦
              (Fin.castSucc_lt_last c).ne (I.injective (h.trans haMax.symm))
            have hne2 : I c.castSucc ≠ jLast + 1 := by rw [hj1]; exact fun h ↦ hnot ⟨c.castSucc, h⟩
            exact (Equiv.swap_apply_of_ne_of_ne hne1 hne2).symm
        · rintro ⟨b, hb⟩
          refine Fin.lastCases ?_ (fun c ↦ ?_) b hb
          · intro hb'
            refine ⟨0, ?_⟩
            simp only [fEmb, OrderEmbedding.coe_ofStrictMono, Fin.cons_zero]
            have hx := congrArg (Equiv.swap jLast (jLast + 1)) hb'
            rw [haMax, Equiv.swap_apply_left, Equiv.swap_apply_self, hj1] at hx
            exact hx
          · intro hc
            refine ⟨c.succ, ?_⟩
            simp only [fEmb, OrderEmbedding.coe_ofStrictMono, Fin.cons_succ]
            have hne1 : I c.castSucc ≠ jLast := fun h ↦
              (Fin.castSucc_lt_last c).ne (I.injective (h.trans haMax.symm))
            have hne2 : I c.castSucc ≠ jLast + 1 := by rw [hj1]; exact fun h ↦ hnot ⟨c.castSucc, h⟩
            have hx := congrArg (Equiv.swap jLast (jLast + 1)) hc
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_self] at hx
            exact hx
      exact congrArg DFunLike.coe heq
    have hc0 : (0 : Fin L) ∈ complSites I := mem_complSites_iff.mpr hnot
    have hcm_pos : 0 < L - (m + 1) := by
      rw [← card_complSites I]; exact Finset.card_pos.mpr ⟨0, hc0⟩
    obtain ⟨k, hk⟩ : ∃ k, L - (m + 1) = k + 1 := ⟨L - (m + 1) - 1, by omega⟩
    conv_lhs => rw [scarBasisKet_def]
    rw [map_sum]
    simp_rw [map_smul, transpositionOp_basisKet]
    let eCast : Fin (L - (m + 1)) ≃ Fin (k + 1) := finCongr hk
    let τ : Equiv.Perm (Fin (L - (m + 1))) := (eCast.trans (finRotate (k + 1))).trans eCast.symm
    rw [sum_scarConfig_comp_perm colors I J (Equiv.swap jLast (jLast + 1)) τ]
    · have hsign_τ : Equiv.Perm.sign τ = (-1) ^ k := by
        have hτ : τ = Equiv.permCongr eCast.symm (finRotate (k + 1)) := by
          ext x; simp [τ]
        rw [hτ, Equiv.Perm.sign_permCongr, sign_finRotate, Nat.add_sub_cancel]
      have hsumI : (∑ b : Fin (m + 1), ((I b : ℕ) + 1)) =
          (∑ c : Fin m, ((I c.castSucc : ℕ) + 1)) + L := by
        rw [Fin.sum_univ_castSucc, haMax]
        have : (jLast : ℕ) + 1 = L := by change (L - 1) + 1 = L; omega
        rw [this]
      have hsumJ : (∑ b : Fin (m + 1), ((J b : ℕ) + 1)) =
          1 + ∑ c : Fin m, ((I c.castSucc : ℕ) + 1) := by
        rw [Fin.sum_univ_succ, ← hJ_eq]; simp
      have hprod : (((Equiv.Perm.sign τ : ℤ) : ℂ) * scarSign I * scarSign J) =
          (-1 : ℂ) ^ (m + 1) := by
        rw [hsign_τ, scarSign_def, scarSign_def, hsumI, hsumJ, cast_units_neg_one_pow, ← pow_add,
          ← pow_add]
        set S := ∑ c : Fin m, ((I c.castSucc : ℕ) + 1)
        have hexp : k + (S + L) + (1 + S) + (m + 1) = 2 * (S + L) := by omega
        calc (-1 : ℂ) ^ (k + (S + L) + (1 + S))
            = (-1 : ℂ) ^ (k + (S + L) + (1 + S)) * ((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1)) := by
                rw [← pow_add, ← two_mul, pow_mul]; norm_num
          _ = (-1 : ℂ) ^ (k + (S + L) + (1 + S) + (m + 1)) * (-1 : ℂ) ^ (m + 1) := by
                rw [← mul_assoc, ← pow_add]
          _ = (-1 : ℂ) ^ (m + 1) := by rw [hexp, pow_mul]; norm_num
      rw [hprod]
    · intro x
      simp only [mem_complSites_iff]
      change (Equiv.swap jLast (jLast + 1) x) ∉ Set.range I ↔
        x ∉ Set.range (bondSwapConfig jLast I)
      rw [mem_range_bondSwapConfig_iff]
    · have hjLast_mem : jLast ∈ complSites J := by
        rw [mem_complSites_iff]
        change jLast ∉ Set.range (bondSwapConfig jLast I)
        rw [mem_range_bondSwapConfig_iff, hj1, Equiv.swap_apply_left]
        exact hnot
      have h0_notMem : (0 : Fin L) ∉ complSites J := by
        rw [mem_complSites_iff, not_not]
        change (0 : Fin L) ∈ Set.range (bondSwapConfig jLast I)
        rw [mem_range_bondSwapConfig_iff, hj1, Equiv.swap_apply_right]
        exact ⟨Fin.last m, haMax⟩
      let isoI : Fin (k + 1) ≃o complSites I :=
        (finCastOrderIso hk).symm.trans (complSiteIso I)
      let isoJ : Fin (k + 1) ≃o complSites J :=
        (finCastOrderIso hk).symm.trans (complSiteIso J)
      have hJ_last : (isoJ (Fin.last k) : Fin L) = jLast := by
        obtain ⟨r, hr⟩ := isoJ.surjective ⟨jLast, hjLast_mem⟩
        have hr_eq : r = Fin.last k := by
          by_contra hne
          have hlt := isoJ.strictMono (lt_of_le_of_ne (Fin.le_last r) hne)
          have h1 : (isoJ r : Fin L) = jLast := congrArg Subtype.val hr
          have h2 : (isoJ (Fin.last k) : Fin L).val < L := (isoJ (Fin.last k) : Fin L).2
          rw [Subtype.mk_lt_mk, h1] at hlt
          change L - 1 < (isoJ (Fin.last k) : Fin L).val at hlt; omega
        subst hr_eq; exact congrArg Subtype.val hr
      have hg_eq : (Fin.cons (0 : Fin L) (fun c : Fin k ↦ (isoJ c.castSucc : Fin L)) :
          Fin (k + 1) → Fin L) = fun r ↦ (isoI r : Fin L) := by
        have hisoI : (fun r : Fin (k + 1) ↦ (isoI r : Fin L)) =
            (complSites I).orderEmbOfFin ((card_complSites I).trans hk) :=
          Finset.orderEmbOfFin_unique _ (fun r ↦ (isoI r).2) (fun r₁ r₂ hr ↦ isoI.strictMono hr)
        rw [hisoI]
        refine Finset.orderEmbOfFin_unique _ (fun r ↦ ?_) (fun r₁ r₂ hr ↦ ?_)
        · refine Fin.cases hc0 (fun c ↦ ?_) r
          simp only [Fin.cons_succ]
          have hcJ : (isoJ c.castSucc : Fin L) ∈ complSites J := (isoJ c.castSucc).2
          have hne_last : (isoJ c.castSucc : Fin L) ≠ jLast := fun h ↦ by
            have := isoJ.injective (Subtype.ext (h.trans hJ_last.symm))
            exact (Fin.castSucc_lt_last c).ne this
          have hne_0 : (isoJ c.castSucc : Fin L) ≠ 0 := fun h ↦ h0_notMem (h ▸ hcJ)
          rw [mem_complSites_iff] at hcJ ⊢
          change (isoJ c.castSucc : Fin L) ∉ Set.range (bondSwapConfig jLast I) at hcJ
          rwa [mem_range_bondSwapConfig_iff, hj1,
            Equiv.swap_apply_of_ne_of_ne hne_last hne_0] at hcJ
        · refine Fin.cases (fun b₂ h ↦ ?_) (fun c₁ b₂ h ↦ ?_) r₁ r₂ hr
          · refine Fin.cases (fun h' ↦ False.elim (lt_irrefl _ h')) (fun c₂ _ ↦ ?_) b₂ h
            simp only [Fin.cons_zero, Fin.cons_succ, Fin.lt_def, Fin.val_zero]
            refine Nat.pos_of_ne_zero fun h0 ↦ ?_
            have hzero : (isoJ c₂.castSucc : Fin L) = 0 := Fin.ext h0
            exact h0_notMem (hzero ▸ (isoJ c₂.castSucc).2)
          · refine Fin.cases (fun h' ↦ False.elim (Nat.not_lt_zero _ h')) (fun c₂ hlt ↦ ?_) b₂ h
            simp only [Fin.cons_succ]
            exact isoJ.strictMono (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mp hlt))
      intro r
      let r' : Fin (k + 1) := eCast r
      have hrJ : (complSiteIso J r : Fin L) = (isoJ r' : Fin L) := rfl
      have hrI : (complSiteIso I (τ r) : Fin L) = (isoI (finRotate (k + 1) r') : Fin L) := rfl
      rw [hrJ, hrI, ← congrFun hg_eq (finRotate (k + 1) r'), hj1]
      refine Fin.lastCases ?_ (fun c ↦ ?_) r'
      · rw [hJ_last, Equiv.swap_apply_left, finRotate_last, Fin.cons_zero]
      · have hne_last : (isoJ c.castSucc : Fin L) ≠ jLast := fun h ↦
          (Fin.castSucc_lt_last c).ne (isoJ.injective (Subtype.ext (h.trans hJ_last.symm)))
        have hne_0 : (isoJ c.castSucc : Fin L) ≠ 0 := fun h ↦
          h0_notMem (h ▸ (isoJ c.castSucc).2)
        have hrot : finRotate (k + 1) c.castSucc = c.succ := Fin.ext (by
          rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last c).ne]; rfl)
        rw [Equiv.swap_apply_of_ne_of_ne hne_last hne_0, hrot, Fin.cons_succ]

/-- Configuration obtained by wrapping a particle from site $0$ to $L - 1$ across the periodic
boundary bond $(L - 1, 0)$. -/
def wrapLeftConfig {L n : ℕ} [NeZero L] (I : SiteConfig L n)
    (_hmem : (0 : Fin L) ∈ Set.range I)
    (_hnot : (⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ : Fin L) ∉ Set.range I) :
    SiteConfig L n :=
  bondSwapConfig ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ I

/-- Periodic wrap-around step left across bond $(L - 1, 0)$:
$P_{L,1} |1, i_2, \dots, i_n\rangle = (-1)^n |i_2, \dots, i_n, L\rangle$. -/
theorem transpositionOp_scarBasisKet_wrapLeft {L N n : ℕ} [NeZero L]
    (colors : Fin ((L - n) + 1) ↪ Fin N) (I : SiteConfig L n)
    (hmem : (0 : Fin L) ∈ Set.range I)
    (hnot : (⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ : Fin L) ∉ Set.range I) :
    transpositionOp L N ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (scarBasisKet colors I) =
      ((-1 : ℂ) ^ n) • scarBasisKet colors (wrapLeftConfig I hmem hnot) := by
  set jLast : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
  have hj1 : jLast + 1 = 0 := fin_last_add_one_eq_zero L
  set J := wrapLeftConfig I hmem hnot
  have hmemJ : jLast ∈ Set.range J := by
    change jLast ∈ Set.range (bondSwapConfig jLast I)
    rw [mem_range_bondSwapConfig_iff, hj1, Equiv.swap_apply_left]; exact hmem
  have hnotJ : (0 : Fin L) ∉ Set.range J := by
    change (0 : Fin L) ∉ Set.range (bondSwapConfig jLast I)
    rw [mem_range_bondSwapConfig_iff, hj1, Equiv.swap_apply_right]; exact hnot
  have hstep := transpositionOp_scarBasisKet_wrapRight colors J hmemJ hnotJ
  have hback : wrapRightConfig J hmemJ hnotJ = I := by
    change bondSwapConfig jLast (bondSwapConfig jLast I) = I
    exact bondSwapConfig_bondSwapConfig jLast I
  rw [hback] at hstep
  have hinv := congrArg (transpositionOp L N jLast) hstep
  rw [transpositionOp_def, swapOp_swapOp, map_smul, ← transpositionOp_def] at hinv
  have hsq : ((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc transpositionOp L N jLast (scarBasisKet colors I)
      = (((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n)) •
          transpositionOp L N jLast (scarBasisKet colors I) := by rw [hsq, one_smul]
    _ = ((-1 : ℂ) ^ n) • ((-1 : ℂ) ^ n) •
          transpositionOp L N jLast (scarBasisKet colors I) := by rw [mul_smul]
    _ = ((-1 : ℂ) ^ n) • scarBasisKet colors J := by rw [← hinv]

/-- Unified single-bond action of `transpositionOp L N j` on `scarBasisKet colors I` for every
bond $j \in \mathrm{Fin}\, L$. -/
theorem transpositionOp_scarBasisKet {L N n : ℕ} [NeZero L] (hL : 2 ≤ L)
    (colors : Fin ((L - n) + 1) ↪ Fin N) (I : SiteConfig L n) (j : Fin L) :
    transpositionOp L N j (scarBasisKet colors I) =
      if j ∈ Set.range I then
        if j + 1 ∈ Set.range I then
          scarBasisKet colors I
        else if (j : ℕ) + 1 < L then
          -scarBasisKet colors (bondSwapConfig j I)
        else
          ((-1 : ℂ) ^ n) • scarBasisKet colors (bondSwapConfig j I)
      else
        if j + 1 ∈ Set.range I then
          if (j : ℕ) + 1 < L then
            -scarBasisKet colors (bondSwapConfig j I)
          else
            ((-1 : ℂ) ^ n) • scarBasisKet colors (bondSwapConfig j I)
        else
          -scarBasisKet colors I := by
  set jLast : Fin L := ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
  have hjLast_iff : ¬ ((j : ℕ) + 1 < L) ↔ j = jLast := by
    constructor
    · intro h; ext; change (j : ℕ) = L - 1; have := j.2; omega
    · rintro rfl; change ¬ (L - 1 + 1 < L); omega
  by_cases hj : j ∈ Set.range I
  · by_cases hj1 : j + 1 ∈ Set.range I
    · simp [hj, hj1, transpositionOp_scarBasisKet_of_mem_of_mem colors I hj hj1]
    · by_cases hlt : (j : ℕ) + 1 < L
      · rcases hj with ⟨a, rfl⟩
        simpa [Set.mem_range_self, hj1, hlt, stepRightConfig] using
          transpositionOp_scarBasisKet_stepRight colors I a hlt hj1
      · have hjeq : j = jLast := hjLast_iff.mp hlt
        subst hjeq
        have hj0 : (0 : Fin L) ∉ Set.range I := by
          rwa [← fin_last_add_one_eq_zero L]
        simpa [hj, hj1, hlt, wrapRightConfig] using
          transpositionOp_scarBasisKet_wrapRight colors I hj hj0
  · by_cases hj1 : j + 1 ∈ Set.range I
    · by_cases hlt : (j : ℕ) + 1 < L
      · rcases hj1 with ⟨a, ha⟩
        have hj1' : j + 1 ∈ Set.range I := ⟨a, ha⟩
        have hstep := transpositionOp_scarBasisKet_stepLeft colors I j a hlt hj ha
        simp only [hj, hj1', hlt, ↓reduceIte]
        exact hstep
      · have hjeq : j = jLast := hjLast_iff.mp hlt
        subst hjeq
        have hj0 : (0 : Fin L) ∈ Set.range I := by
          rwa [← fin_last_add_one_eq_zero L]
        have hwrap := transpositionOp_scarBasisKet_wrapLeft colors I hj0 hj
        simp only [hj, hj1, hlt, ↓reduceIte]
        exact hwrap
    · simp [hj, hj1, transpositionOp_scarBasisKet_of_notMem_of_notMem hL colors I hj hj1]

/-- Nearest-neighbor transposition operators preserve `scarSubspace colors`. -/
theorem transpositionOp_mapsTo_scarSubspace {L N n : ℕ} [NeZero L] (hL : 2 ≤ L)
    (colors : Fin ((L - n) + 1) ↪ Fin N) (j : Fin L) :
    Set.MapsTo (transpositionOp L N j) (scarSubspace colors) (scarSubspace colors) := by
  intro ψ hψ
  rw [SetLike.mem_coe, scarSubspace_def] at hψ
  change transpositionOp L N j ψ ∈ scarSubspace colors
  induction hψ using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨I, rfl⟩
    rw [transpositionOp_scarBasisKet hL colors I j]
    have hmemI : scarBasisKet colors I ∈ scarSubspace colors :=
      scarSubspace_def colors ▸ Submodule.subset_span ⟨I, rfl⟩
    have hmemJ : scarBasisKet colors (bondSwapConfig j I) ∈ scarSubspace colors :=
      scarSubspace_def colors ▸ Submodule.subset_span ⟨bondSwapConfig j I, rfl⟩
    split_ifs
    · exact hmemI
    · exact Submodule.neg_mem _ hmemJ
    · exact Submodule.smul_mem _ _ hmemJ
    · exact Submodule.neg_mem _ hmemJ
    · exact Submodule.smul_mem _ _ hmemJ
    · exact Submodule.neg_mem _ hmemI
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- Diagonal anisotropy operators preserve `scarSubspace colors`. -/
theorem anisotropyOp_mapsTo_scarSubspace {L N n : ℕ} [NeZero L] (hL : 2 ≤ L)
    (colors : Fin ((L - n) + 1) ↪ Fin N) (j : Fin L) :
    Set.MapsTo (anisotropyOp L N j) (scarSubspace colors) (scarSubspace colors) := by
  intro ψ hψ
  rw [SetLike.mem_coe, scarSubspace_def] at hψ
  change anisotropyOp L N j ψ ∈ scarSubspace colors
  induction hψ using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨I, rfl⟩
    by_cases hand : j ∈ Set.range I ∧ j + 1 ∈ Set.range I
    · rw [anisotropyOp_scarBasisKet_of_mem_of_mem colors I hand.1 hand.2]
      exact scarSubspace_def colors ▸ Submodule.subset_span ⟨I, rfl⟩
    · rw [anisotropyOp_scarBasisKet_of_not_and hL colors I hand]
      exact Submodule.zero_mem _
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The spin-chain Hamiltonian leaves the maximally antisymmetrized subspace `scarSubspace colors`
invariant for every anisotropy parameter $\Delta \in \mathbb{R}$. -/
theorem hamiltonian_mapsTo_scarSubspace {L N n : ℕ} [NeZero L] (hL : 2 ≤ L) (Δ : ℝ)
    (colors : Fin ((L - n) + 1) ↪ Fin N) :
    Set.MapsTo (hamiltonian L N Δ) (scarSubspace colors) (scarSubspace colors) := by
  intro ψ hψ
  change hamiltonian L N Δ ψ ∈ scarSubspace colors
  rw [hamiltonian_apply]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.add_mem _
    (transpositionOp_mapsTo_scarSubspace hL colors j hψ)
    (Submodule.smul_mem _ _ (anisotropyOp_mapsTo_scarSubspace hL colors j hψ))

end Papers.arxiv_2205_03425

end
