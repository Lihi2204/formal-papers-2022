module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umberto Martínez-Peñas, "Doubly and triply
   extended MSRD codes", arXiv:2212.05528 (v1), https://arxiv.org/abs/2212.05528. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_05528.Defs

/-!
# Section 3: Multiply Extended Codes

This module formalizes Section 3 ("Multiply extended codes", `main.tex:136-225`) of
Umberto Martínez-Peñas, *Doubly and triply extended MSRD codes* (`arXiv:2212.05528v1`):

1. **Multiply extended generator matrices and subcodes (`main.tex:142-156, 184`)**:
   - `multiplyExtendedMatrixEmb`, `multiplyExtendedCodeEmb`, `subcodeEmb`: the multiply extended
     generator matrix $G_e \in F^{k \times (\iota \oplus \mathrm{Fin}\,t)}$, the code
     $\mathcal{C}_e$ it generates, and the subcodes $\mathcal{C}_I \le F^\iota$ for an arbitrary
     row embedding $e : \mathrm{Fin}\,t \hookrightarrow \mathrm{Fin}\,k$.
   - `multiplyExtendedMatrix`, `multiplyExtendedCode`, `subcodeI`: specialization to the first $t$
     rows via `Fin.castLEEmb ht` (`main.tex:144-154`), with `subcodeI_eq_sup` proving
     $\mathcal{C}_I = \langle \{ \mathbf{g}_i \mid i \in I \} \rangle +
     \langle \mathbf{g}_{t+1}, \ldots, \mathbf{g}_k \rangle$.
   - `linearIndependent_row_multiplyExtendedMatrixEmb`, `finrank_multiplyExtendedCodeEmb`,
     `finrank_multiplyExtendedCode`, `finrank_subcodeEmb`, `finrank_subcodeI`,
     `subcodeEmb_eq_bot_iff`, `subcodeI_eq_bot_iff`: linear independence of the rows of $G_e$ and
     the dimension formulas $\dim(\mathcal{C}_e) = k$ and $\dim(\mathcal{C}_I) = k + |I| - t$.
2. **Theorem 1 (`\label{th multiply extended}`, `main.tex:142-176`)**:
   - `minWeight_multiplyExtendedCodeEmb`, `minWeight_multiplyExtendedCode`,
     `subcodeDist_multiplyExtendedCodeEmb`, `subcodeDist_multiplyExtendedCode`:
     $d_e(\mathcal{C}_e) = \min \{ d_I + |I| \mid I \subseteq [t] \}$.
3. **Corollary 1 (`\label{cor multiply singleton}`, `main.tex:180-195`) & Remark 1
   (`main.tex:197-199`)**:
   - `attainsSingletonBound_multiplyExtendedCodeEmb_iff`,
     `attainsSingletonBound_multiplyExtendedCode_iff`,
     `attainsSingletonBound_multiplyExtendedCodeEmb_iff_ne_bot`,
     `attainsSingletonBound_multiplyExtendedCode_iff_ne_bot`: $\mathcal{C}_e$ attains the Singleton
     bound for $d_e$ if and only if every $\mathcal{C}_I$ ($I \subseteq [t]$) attains the Singleton
     bound for $d$.
   - `extWeight_hammingNorm_eq_hammingNorm`, `isMDS_multiplyExtendedCode_self_iff`,
     `isMDS_multiplyExtendedCode_self_iff_submatrix_det_ne_zero`: Remark 1 specialization when
     $t = k$ and $d = d_H$, recovering the square-submatrix invertibility characterization of
     systematic MDS generator matrices.
4. **Subcode inclusion lattice and Proposition 1 (`\label{prop dual lattice}`,
   `main.tex:201-222`)**:
   - `subcodeEmb_sup`, `subcodeEmb_inf`, `subcodeEmb_le_iff`, `subcodeEmb_injective`,
     `subcodeI_sup`, `subcodeI_inf`, `subcodeI_le_iff`, `subcodeI_injective`: the map
     $I \mapsto \mathcal{C}_I$ is a lattice isomorphism onto its image.
   - `IsCodeLatticeEmbedding`, `isCodeLatticeEmbedding_subcodeEmb`,
     `isCodeLatticeEmbedding_subcodeI`, `dualCodeFamily`, `dualCodeFamily_union`,
     `dualCodeFamily_inter`, `dualCodeFamily_le_iff`, `dualCodeFamily_injective`,
     `isCodeLatticeEmbedding_dualCodeFamily`, `isCodeLatticeEmbedding_dualCodeFamily_iff`:
     Proposition 1 for the dual family $\mathcal{D}_I = (\mathcal{C}_{I^c})^\perp$.
-/

public section

noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2212_05528

variable {F : Type*} [Field F] {ι : Type*}

/-! ### Multiply Extended Generator Matrices and Subcodes (`main.tex:142-156`) -/

/-- The multiply extended $k \times (n + t)$ generator matrix $G_e$ placing the $t \times t$
identity block on the rows indexed by $e : \mathrm{Fin}\,t \hookrightarrow \mathrm{Fin}\,k$
(`main.tex:144-153`). -/
def multiplyExtendedMatrixEmb {k t : ℕ} (g : Fin k → ι → F) (e : Fin t ↪ Fin k) :
    Matrix (Fin k) (ι ⊕ Fin t) F :=
  Matrix.of fun s col ↦
    match col with
    | Sum.inl p => g s p
    | Sum.inr j => if s = e j then 1 else 0

/-- Left-block entry of `multiplyExtendedMatrixEmb`. -/
@[simp]
theorem multiplyExtendedMatrixEmb_inl {k t : ℕ} (g : Fin k → ι → F) (e : Fin t ↪ Fin k)
    (s : Fin k) (p : ι) :
    multiplyExtendedMatrixEmb g e s (Sum.inl p) = g s p := by rfl

/-- Right-block entry of `multiplyExtendedMatrixEmb`. -/
@[simp]
theorem multiplyExtendedMatrixEmb_inr {k t : ℕ} (g : Fin k → ι → F) (e : Fin t ↪ Fin k)
    (s : Fin k) (j : Fin t) :
    multiplyExtendedMatrixEmb g e s (Sum.inr j) = if s = e j then 1 else 0 := by rfl

/-- The multiply extended linear code $\mathcal{C}_e \le F^{\iota \oplus \mathrm{Fin}\,t}$
generated by the rows of `multiplyExtendedMatrixEmb g e` (`main.tex:143`). -/
def multiplyExtendedCodeEmb {k t : ℕ} (g : Fin k → ι → F) (e : Fin t ↪ Fin k) :
    TauCeti.LinearCode F (ι ⊕ Fin t) :=
  (multiplyExtendedMatrixEmb g e).generatedBy

/-- Definition equation for `multiplyExtendedCodeEmb`. -/
theorem multiplyExtendedCodeEmb_def {k t : ℕ} (g : Fin k → ι → F) (e : Fin t ↪ Fin k) :
    multiplyExtendedCodeEmb g e = (multiplyExtendedMatrixEmb g e).generatedBy := by rfl

/-- The row index set $e(I) \cup ([k] \setminus e([t])) \subseteq \mathrm{Fin}\,k$ spanning the
subcode $\mathcal{C}_I$ (`main.tex:154`). -/
def subcodeIndexSetEmb {k t : ℕ} (e : Fin t ↪ Fin k) (I : Finset (Fin t)) : Finset (Fin k) :=
  I.map e ∪ (Finset.univ \ Finset.univ.map e)

/-- Membership in `subcodeIndexSetEmb e I`. -/
@[simp]
theorem mem_subcodeIndexSetEmb {k t : ℕ} (e : Fin t ↪ Fin k) (I : Finset (Fin t)) (s : Fin k) :
    s ∈ subcodeIndexSetEmb e I ↔ s ∈ I.map e ∨ s ∉ Finset.univ.map e := by
  simp [subcodeIndexSetEmb]

/-- For an embedded index $e(j)$, $e(j) \in \mathrm{subcodeIndexSetEmb}\,e\,I \iff j \in I$. -/
theorem apply_mem_subcodeIndexSetEmb {k t : ℕ} (e : Fin t ↪ Fin k) (I : Finset (Fin t))
    (j : Fin t) :
    e j ∈ subcodeIndexSetEmb e I ↔ j ∈ I := by
  simp [subcodeIndexSetEmb]

/-- The subcode $\mathcal{C}_I \le F^\iota$ spanned by $\{ \mathbf{g}_{e(i)} \mid i \in I \} \cup
\{ \mathbf{g}_s \mid s \notin e([t]) \}$ (`main.tex:154`). -/
def subcodeEmb {k t : ℕ} (g : Fin k → ι → F) (e : Fin t ↪ Fin k) (I : Finset (Fin t)) :
    TauCeti.LinearCode F ι :=
  Submodule.span F (g '' ((I.map e ∪ (Finset.univ \ Finset.univ.map e) : Finset (Fin k)) :
    Set (Fin k)))

/-- Definition equation for `subcodeEmb` in terms of `subcodeIndexSetEmb`. -/
theorem subcodeEmb_def {k t : ℕ} (g : Fin k → ι → F) (e : Fin t ↪ Fin k) (I : Finset (Fin t)) :
    subcodeEmb g e I = Submodule.span F (g '' (subcodeIndexSetEmb e I : Set (Fin k))) := by rfl

/-- The canonical multiply extended generator matrix $G_e$ of Theorem 1
(`\label{th multiply extended}`, `main.tex:144-153`), placing the $t \times t$ identity matrix on
the first $t$ rows ($t \le k$). -/
def multiplyExtendedMatrix {k : ℕ} (g : Fin k → ι → F) (t : ℕ) (ht : t ≤ k) :
    Matrix (Fin k) (ι ⊕ Fin t) F :=
  multiplyExtendedMatrixEmb g (Fin.castLEEmb ht)

/-- Definition equation for `multiplyExtendedMatrix`. -/
theorem multiplyExtendedMatrix_def {k : ℕ} (g : Fin k → ι → F) (t : ℕ) (ht : t ≤ k) :
    multiplyExtendedMatrix g t ht = multiplyExtendedMatrixEmb g (Fin.castLEEmb ht) := by rfl

/-- Left-block entry of `multiplyExtendedMatrix`. -/
@[simp]
theorem multiplyExtendedMatrix_inl {k : ℕ} (g : Fin k → ι → F) (t : ℕ) (ht : t ≤ k)
    (s : Fin k) (p : ι) :
    multiplyExtendedMatrix g t ht s (Sum.inl p) = g s p := by rfl

/-- Right-block entry of `multiplyExtendedMatrix`. -/
@[simp]
theorem multiplyExtendedMatrix_inr {k : ℕ} (g : Fin k → ι → F) (t : ℕ) (ht : t ≤ k)
    (s : Fin k) (j : Fin t) :
    multiplyExtendedMatrix g t ht s (Sum.inr j) =
      if s = Fin.castLE ht j then 1 else 0 := by rfl

/-- The canonical multiply extended code $\mathcal{C}_e \le F^{\iota \oplus \mathrm{Fin}\,t}$
generated by `multiplyExtendedMatrix g t ht` (`main.tex:143`). -/
def multiplyExtendedCode {k : ℕ} (g : Fin k → ι → F) (t : ℕ) (ht : t ≤ k) :
    TauCeti.LinearCode F (ι ⊕ Fin t) :=
  multiplyExtendedCodeEmb g (Fin.castLEEmb ht)

/-- Definition equation for `multiplyExtendedCode`. -/
theorem multiplyExtendedCode_def {k : ℕ} (g : Fin k → ι → F) (t : ℕ) (ht : t ≤ k) :
    multiplyExtendedCode g t ht = multiplyExtendedCodeEmb g (Fin.castLEEmb ht) := by rfl

/-- The subcode $\mathcal{C}_I = \langle \{ \mathbf{g}_i \mid i \in I \} \rangle +
\langle \mathbf{g}_{t+1}, \ldots, \mathbf{g}_k \rangle \le F^\iota$ for $I \subseteq [t]$
(`main.tex:154`). -/
def subcodeI {k : ℕ} (g : Fin k → ι → F) (t : ℕ) (ht : t ≤ k) (I : Finset (Fin t)) :
    TauCeti.LinearCode F ι :=
  subcodeEmb g (Fin.castLEEmb ht) I

/-- Definition equation for `subcodeI`. -/
theorem subcodeI_def {k : ℕ} (g : Fin k → ι → F) (t : ℕ) (ht : t ≤ k) (I : Finset (Fin t)) :
    subcodeI g t ht I = subcodeEmb g (Fin.castLEEmb ht) I := by rfl

/-- Decomposition of `subcodeEmb g e I` as the supremum of the span over $I$ and the span over the
remaining $k - t$ rows (`main.tex:154`). -/
theorem subcodeEmb_eq_sup {k t : ℕ} (g : Fin k → ι → F) (e : Fin t ↪ Fin k)
    (I : Finset (Fin t)) :
    subcodeEmb g e I =
      Submodule.span F (Set.image (fun i : Fin t ↦ g (e i)) I) ⊔
        Submodule.span F (g '' ((Finset.univ \ Finset.univ.map e : Finset (Fin k)) :
          Set (Fin k))) := by
  rw [subcodeEmb, Finset.coe_union, Set.image_union, Submodule.span_union]
  congr 2
  ext x
  simp [Set.mem_image]

/-- Decomposition of `subcodeI g t ht I` matching
$\mathcal{C}_I = \langle \{ \mathbf{g}_i \mid i \in I \} \rangle +
\langle \mathbf{g}_{t+1}, \ldots, \mathbf{g}_k \rangle$ (`main.tex:154`). -/
theorem subcodeI_eq_sup {k : ℕ} (g : Fin k → ι → F) (t : ℕ) (ht : t ≤ k)
    (I : Finset (Fin t)) :
    subcodeI g t ht I =
      Submodule.span F (Set.image (fun i : Fin t ↦ g (Fin.castLE ht i)) I) ⊔
        Submodule.span F {x | ∃ s : Fin k, t ≤ (s : ℕ) ∧ g s = x} := by
  rw [subcodeI, subcodeEmb_eq_sup]
  congr 2
  ext x
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_map, Fin.castLEEmb_apply, not_exists, Set.mem_ofPred_eq]
  refine exists_congr fun s ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact h ⟨s.1, hlt⟩ rfl
  · rintro hle j rfl
    exact Nat.not_lt.mpr hle j.2

/-! ### Linear Independence and Dimension Formulas (`main.tex:143, 184`) -/

/-- Left-block projection of a codeword $a \cdot G_e$ in `multiplyExtendedCodeEmb g e`. -/
theorem vecMul_multiplyExtendedMatrixEmb_inl {k t : ℕ} (g : Fin k → ι → F) (e : Fin t ↪ Fin k)
    (a : Fin k → F) :
    (a ᵥ* multiplyExtendedMatrixEmb g e) ∘ Sum.inl = ∑ s : Fin k, a s • g s := by
  ext p
  simp [Matrix.vecMul, dotProduct]

/-- Right-block coordinate of a codeword $a \cdot G_e$ in `multiplyExtendedCodeEmb g e`. -/
@[simp]
theorem vecMul_multiplyExtendedMatrixEmb_inr {k t : ℕ} (g : Fin k → ι → F) (e : Fin t ↪ Fin k)
    (a : Fin k → F) (j : Fin t) :
    (a ᵥ* multiplyExtendedMatrixEmb g e) (Sum.inr j) = a (e j) := by
  simp [Matrix.vecMul, dotProduct]

/-- If the rows of $g$ are linearly independent, then the rows of `multiplyExtendedMatrixEmb g e`
are linearly independent (`main.tex:143`). -/
theorem linearIndependent_row_multiplyExtendedMatrixEmb {k t : ℕ} {g : Fin k → ι → F}
    (hli : LinearIndependent F g) (e : Fin t ↪ Fin k) :
    LinearIndependent F (multiplyExtendedMatrixEmb g e).row := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro a ha
  apply hli a
  ext p
  have hp := congrFun ha (Sum.inl p)
  simpa using hp

/-- If the rows of $g$ are linearly independent, then the rows of `multiplyExtendedMatrix g t ht`
are linearly independent (`main.tex:143`). -/
theorem linearIndependent_row_multiplyExtendedMatrix {k : ℕ} {g : Fin k → ι → F}
    (hli : LinearIndependent F g) (t : ℕ) (ht : t ≤ k) :
    LinearIndependent F (multiplyExtendedMatrix g t ht).row :=
  linearIndependent_row_multiplyExtendedMatrixEmb hli (Fin.castLEEmb ht)

/-- When $\mathbf{g}_1, \ldots, \mathbf{g}_k$ are linearly independent, the multiply extended code
$\mathcal{C}_e$ has dimension $k$ (`main.tex:143, 184`). -/
theorem finrank_multiplyExtendedCodeEmb {k t : ℕ} {g : Fin k → ι → F}
    (hli : LinearIndependent F g) (e : Fin t ↪ Fin k) :
    Module.finrank F (multiplyExtendedCodeEmb g e) = k := by
  have hgen := (multiplyExtendedMatrixEmb g e).isGeneratorMatrix_generatedBy
  have hcard :=
    TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hgen
      (linearIndependent_row_multiplyExtendedMatrixEmb hli e)
  rw [multiplyExtendedCodeEmb_def, ← hcard]
  simp

/-- When $\mathbf{g}_1, \ldots, \mathbf{g}_k$ are linearly independent,
$\dim_F(\mathcal{C}_e) = k$ (`main.tex:143, 184`). -/
theorem finrank_multiplyExtendedCode {k : ℕ} {g : Fin k → ι → F}
    (hli : LinearIndependent F g) (t : ℕ) (ht : t ≤ k) :
    Module.finrank F (multiplyExtendedCode g t ht) = k :=
  finrank_multiplyExtendedCodeEmb hli (Fin.castLEEmb ht)

/-- For $k \ge 1$ and linearly independent rows $g$, `multiplyExtendedCodeEmb g e` is nonzero. -/
theorem multiplyExtendedCodeEmb_ne_bot {k t : ℕ} (hk : 1 ≤ k) {g : Fin k → ι → F}
    (hli : LinearIndependent F g) (e : Fin t ↪ Fin k) :
    multiplyExtendedCodeEmb g e ≠ ⊥ := by
  intro hbot
  have hfin := finrank_multiplyExtendedCodeEmb hli e
  rw [hbot, finrank_bot] at hfin
  omega

/-- For $k \ge 1$ and linearly independent rows $g$, `multiplyExtendedCode g t ht` is nonzero. -/
theorem multiplyExtendedCode_ne_bot {k : ℕ} (hk : 1 ≤ k) {g : Fin k → ι → F}
    (hli : LinearIndependent F g) (t : ℕ) (ht : t ≤ k) :
    multiplyExtendedCode g t ht ≠ ⊥ :=
  multiplyExtendedCodeEmb_ne_bot hk hli (Fin.castLEEmb ht)

/-- Cardinality of `subcodeIndexSetEmb e I`: $|e(I) \cup ([k] \setminus e([t]))| = k + |I| - t$. -/
theorem card_subcodeIndexSetEmb {k t : ℕ} (e : Fin t ↪ Fin k) (I : Finset (Fin t)) :
    (subcodeIndexSetEmb e I).card = k + I.card - t := by
  have hdisj : Disjoint (I.map e) (Finset.univ \ Finset.univ.map e) := by
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
    rw [Finset.mem_sdiff] at hs₂
    exact hs₂.2 (Finset.map_subset_map.mpr (Finset.subset_univ I) hs₁)
  have hsub : Finset.univ.map e ⊆ (Finset.univ : Finset (Fin k)) := Finset.subset_univ _
  have hle : t ≤ k := by
    simpa using Finset.card_le_card hsub
  rw [subcodeIndexSetEmb, Finset.card_union_of_disjoint hdisj, Finset.card_map,
    Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, Finset.card_map,
    Finset.card_univ, Fintype.card_fin]
  omega

/-- Helper: dimension of the span of $g(S)$ for a subset $S \subseteq \mathrm{Fin}\,k$ under
`LinearIndependent F g`. -/
private theorem finrank_span_image_eq_card {k : ℕ} {g : Fin k → ι → F}
    (hli : LinearIndependent F g) (S : Finset (Fin k)) :
    Module.finrank F (Submodule.span F (g '' (S : Set (Fin k)))) = S.card := by
  have hliS : LinearIndependent F (fun x : S ↦ g x.1) :=
    hli.comp ((↑) : S → Fin k) Subtype.val_injective
  have himg : g '' (S : Set (Fin k)) = Set.range (fun x : S ↦ g x.1) := by
    ext v
    simp
  rw [himg, finrank_span_eq_card hliS, Fintype.card_coe]

/-- When $\mathbf{g}_1, \ldots, \mathbf{g}_k$ are linearly independent,
$\dim_F(\mathcal{C}_I) = k + |I| - t$ (`main.tex:184`). -/
theorem finrank_subcodeEmb {k t : ℕ} {g : Fin k → ι → F} (hli : LinearIndependent F g)
    (e : Fin t ↪ Fin k) (I : Finset (Fin t)) :
    Module.finrank F (subcodeEmb g e I) = k + I.card - t := by
  rw [subcodeEmb_def, finrank_span_image_eq_card hli, card_subcodeIndexSetEmb]

/-- When $\mathbf{g}_1, \ldots, \mathbf{g}_k$ are linearly independent,
$\dim_F(\mathcal{C}_I) = k + |I| - t$ (`main.tex:184`). -/
theorem finrank_subcodeI {k : ℕ} {g : Fin k → ι → F} (hli : LinearIndependent F g)
    (t : ℕ) (ht : t ≤ k) (I : Finset (Fin t)) :
    Module.finrank F (subcodeI g t ht I) = k + I.card - t :=
  finrank_subcodeEmb hli (Fin.castLEEmb ht) I

/-- Helper: an element belongs to the span of $g(S)$ if and only if it is a linear combination
$\sum_{s \in \mathrm{Fin}\,k} a_s \mathbf{g}_s$ with $a_s = 0$ for all $s \notin S$. -/
private theorem mem_span_image_iff_exists_sum {k : ℕ} (g : Fin k → ι → F) (S : Finset (Fin k))
    (x : ι → F) :
    x ∈ Submodule.span F (g '' (S : Set (Fin k))) ↔
      ∃ a : Fin k → F, (∀ s ∉ S, a s = 0) ∧ ∑ s : Fin k, a s • g s = x := by
  classical
  constructor
  · intro hmem
    rw [Submodule.mem_span_image_iff_exists_fun] at hmem
    rcases hmem with ⟨t, htS, c, rfl⟩
    refine ⟨fun s ↦ if h : s ∈ t then c ⟨s, h⟩ else 0, fun s hs ↦ ?_, ?_⟩
    · have hst : s ∉ t := fun h ↦ hs (htS h)
      simp [hst]
    · have hsub :
          ∑ s : Fin k, (if h : s ∈ t then c ⟨s, h⟩ else 0) • g s =
            ∑ s ∈ t, (if h : s ∈ t then c ⟨s, h⟩ else 0) • g s := by
        refine (Finset.sum_subset (Finset.subset_univ t) fun s _ hs ↦ ?_).symm
        simp [hs]
      rw [hsub, ← Finset.sum_attach t]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.2]
  · rintro ⟨a, ha, rfl⟩
    have hsum : ∑ s : Fin k, a s • g s = ∑ s ∈ S, a s • g s := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun s _ hs ↦ ?_).symm
      rw [ha s hs, zero_smul]
    rw [hsum]
    refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨s, hs, rfl⟩

/-- Helper: under `LinearIndependent F g`, a vector $\sum_s a_s \mathbf{g}_s$ lies in the span of
$g(S)$ if and only if $a_s = 0$ for all $s \notin S$. -/
private theorem sum_mem_span_image_iff {k : ℕ} {g : Fin k → ι → F}
    (hli : LinearIndependent F g) (S : Finset (Fin k)) (a : Fin k → F) :
    (∑ s : Fin k, a s • g s) ∈ Submodule.span F (g '' (S : Set (Fin k))) ↔
      ∀ s ∉ S, a s = 0 := by
  rw [mem_span_image_iff_exists_sum]
  constructor
  · rintro ⟨b, hb, hsum⟩
    have heq := (Fintype.linearIndependent_iff.mp hli) (fun s ↦ b s - a s) (by
      simp only [sub_smul, Finset.sum_sub_distrib, hsum, sub_self])
    intro s hs
    rw [← sub_eq_zero.mp (heq s), hb s hs]
  · intro ha
    exact ⟨a, ha, rfl⟩

/-- Helper: under `LinearIndependent F g`, the span of $g(S_1)$ is contained in the span of
$g(S_2)$ if and only if $S_1 \subseteq S_2$. -/
private theorem span_image_le_span_image_iff {k : ℕ} {g : Fin k → ι → F}
    (hli : LinearIndependent F g) (S₁ S₂ : Finset (Fin k)) :
    Submodule.span F (g '' (S₁ : Set (Fin k))) ≤
      Submodule.span F (g '' (S₂ : Set (Fin k))) ↔ S₁ ⊆ S₂ := by
  classical
  constructor
  · intro hle s hs₁
    have hmem : g s ∈ Submodule.span F (g '' (S₂ : Set (Fin k))) :=
      hle (Submodule.subset_span ⟨s, hs₁, rfl⟩)
    have hsum : (∑ i : Fin k, (if i = s then (1 : F) else 0) • g i) = g s := by
      simp
    rw [← hsum, sum_mem_span_image_iff hli S₂] at hmem
    by_contra hs₂
    have h0 := hmem s hs₂
    simp at h0
  · intro hsub
    exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub))

/-- Helper: under `LinearIndependent F g`, the intersection of the spans of $g(S_1)$ and $g(S_2)$
is the span of $g(S_1 \cap S_2)$. -/
private theorem span_image_inf_span_image {k : ℕ} {g : Fin k → ι → F}
    (hli : LinearIndependent F g) (S₁ S₂ : Finset (Fin k)) :
    Submodule.span F (g '' (S₁ : Set (Fin k))) ⊓
      Submodule.span F (g '' (S₂ : Set (Fin k))) =
        Submodule.span F (g '' ((S₁ ∩ S₂ : Finset (Fin k)) : Set (Fin k))) := by
  classical
  refine le_antisymm ?_ (le_inf
    (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
    (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right))))
  intro x hx
  rcases hx with ⟨hx₁, hx₂⟩
  change x ∈ Submodule.span F (g '' (S₁ : Set (Fin k))) at hx₁
  change x ∈ Submodule.span F (g '' (S₂ : Set (Fin k))) at hx₂
  rw [mem_span_image_iff_exists_sum] at hx₁
  rcases hx₁ with ⟨a, ha₁, rfl⟩
  rw [sum_mem_span_image_iff hli] at hx₂ ⊢
  intro s hs
  rw [Finset.mem_inter, not_and_or] at hs
  rcases hs with hs₁ | hs₂
  · exact ha₁ s hs₁
  · exact hx₂ s hs₂

/-- Under `LinearIndependent F g`, $\mathcal{C}_I = \{0\}$ if and only if $t = k$ and
$I = \varnothing$. -/
theorem subcodeEmb_eq_bot_iff {k t : ℕ} {g : Fin k → ι → F} (hli : LinearIndependent F g)
    (e : Fin t ↪ Fin k) (I : Finset (Fin t)) :
    subcodeEmb g e I = ⊥ ↔ t = k ∧ I = ∅ := by
  have hbot : (⊥ : TauCeti.LinearCode F ι) =
      Submodule.span F (g '' ((∅ : Finset (Fin k)) : Set (Fin k))) := by
    simp
  rw [subcodeEmb_def, hbot, le_antisymm_iff,
    span_image_le_span_image_iff hli _ ∅,
    span_image_le_span_image_iff hli ∅ _,
    and_iff_left (Finset.empty_subset _), Finset.subset_empty]
  have hle : t ≤ k := by
    simpa using Finset.card_le_card (Finset.subset_univ (Finset.univ.map e))
  constructor
  · intro hemp
    have hcard := congrArg Finset.card hemp
    rw [card_subcodeIndexSetEmb, Finset.card_empty] at hcard
    have hI0 : I.card = 0 := by omega
    exact ⟨by omega, Finset.card_eq_zero.mp hI0⟩
  · rintro ⟨rfl, rfl⟩
    rw [← Finset.card_eq_zero, card_subcodeIndexSetEmb, Finset.card_empty]
    omega

/-- Under `LinearIndependent F g`, `subcodeI g t ht I = ⊥ ↔ t = k ∧ I = ∅`. -/
theorem subcodeI_eq_bot_iff {k : ℕ} {g : Fin k → ι → F} (hli : LinearIndependent F g)
    (t : ℕ) (ht : t ≤ k) (I : Finset (Fin t)) :
    subcodeI g t ht I = ⊥ ↔ t = k ∧ I = ∅ :=
  subcodeEmb_eq_bot_iff hli (Fin.castLEEmb ht) I

/-- For $I = \mathrm{Finset.univ}$, `subcodeIndexSetEmb e Finset.univ = Finset.univ`. -/
@[simp]
theorem subcodeIndexSetEmb_univ {k t : ℕ} (e : Fin t ↪ Fin k) :
    subcodeIndexSetEmb e Finset.univ = Finset.univ := by
  ext s
  simp [subcodeIndexSetEmb]

/-- For $k \ge 1$ and linearly independent rows $g$, `subcodeEmb g e Finset.univ ≠ ⊥`. -/
theorem subcodeEmb_univ_ne_bot {k t : ℕ} (hk : 1 ≤ k) {g : Fin k → ι → F}
    (hli : LinearIndependent F g) (e : Fin t ↪ Fin k) :
    subcodeEmb g e Finset.univ ≠ ⊥ := by
  intro hbot
  have hfin := finrank_subcodeEmb hli e Finset.univ
  have hle : t ≤ k := by
    simpa using Finset.card_le_card (Finset.subset_univ (Finset.univ.map e))
  rw [hbot, finrank_bot, Finset.card_univ, Fintype.card_fin] at hfin
  omega

/-! ### Theorem 1: Minimum Distance of Multiply Extended Codes (`main.tex:142-176`) -/

/-- The Hamming weight of the right-hand block $(a \cdot G_e)_2 \in F^{\mathrm{Fin}\,t}$ equals the
number of indices $j \in \mathrm{Fin}\,t$ with $a(e(j)) \neq 0$ (`main.tex:160-165`). -/
theorem hammingNorm_vecMul_multiplyExtendedMatrixEmb_inr [DecidableEq F] {k t : ℕ}
    (g : Fin k → ι → F) (e : Fin t ↪ Fin k) (a : Fin k → F) :
    hammingNorm ((a ᵥ* multiplyExtendedMatrixEmb g e) ∘ Sum.inr) =
      (Finset.univ.filter fun j : Fin t ↦ a (e j) ≠ 0).card := by
  simp [hammingNorm]

/-- The left-hand block $(a \cdot G_e)_1$ belongs to $\mathcal{C}_I$ where
$I = \{ j \in \mathrm{Fin}\,t \mid a(e(j)) \neq 0 \}$ (`main.tex:160-161`). -/
theorem vecMul_multiplyExtendedMatrixEmb_inl_mem_subcodeEmb [DecidableEq F] {k t : ℕ}
    (g : Fin k → ι → F) (e : Fin t ↪ Fin k) (a : Fin k → F) :
    (a ᵥ* multiplyExtendedMatrixEmb g e) ∘ Sum.inl ∈
      subcodeEmb g e (Finset.univ.filter fun j : Fin t ↦ a (e j) ≠ 0) := by
  rw [vecMul_multiplyExtendedMatrixEmb_inl, subcodeEmb_def, mem_span_image_iff_exists_sum]
  refine ⟨a, fun s hs ↦ ?_, rfl⟩
  have hmem : s ∈ Finset.univ.map e := by
    by_contra hnot
    exact hs (mem_subcodeIndexSetEmb e _ s |>.mpr (Or.inr hnot))
  rcases Finset.mem_map.mp hmem with ⟨j, _, rfl⟩
  simp only [apply_mem_subcodeIndexSetEmb, Finset.mem_filter, Finset.mem_univ, true_and,
    Classical.not_not] at hs
  exact hs

/-- If the rows of $g$ are linearly independent and $a \cdot G_e \neq 0$, then its left-hand block
$(a \cdot G_e)_1$ is nonzero (`main.tex:160-166`). -/
theorem vecMul_multiplyExtendedMatrixEmb_inl_ne_zero {k t : ℕ} {g : Fin k → ι → F}
    (hli : LinearIndependent F g) (e : Fin t ↪ Fin k) {a : Fin k → F}
    (hc : a ᵥ* multiplyExtendedMatrixEmb g e ≠ 0) :
    (a ᵥ* multiplyExtendedMatrixEmb g e) ∘ Sum.inl ≠ 0 := by
  intro h0
  rw [vecMul_multiplyExtendedMatrixEmb_inl] at h0
  have ha0 : a = 0 := by
    ext s
    exact Fintype.linearIndependent_iff.mp hli a h0 s
  apply hc
  simp [ha0]

/-- **Theorem 1** (`\label{th multiply extended}`, `main.tex:142-176`, general embedding version):
for linearly independent $\mathbf{g}_1, \ldots, \mathbf{g}_k \in F^\iota$ ($k \ge 1$) and any
weight function `wt`, the minimum distance of the multiply extended code $\mathcal{C}_e$ for the
extended metric $d_e = d + d_H$ is
$$
  d_e(\mathcal{C}_e) = \min \{ d(\mathcal{C}_I) + |I| \mid I \subseteq [t],\,
    \mathcal{C}_I \neq \{0\} \}.
$$ -/
theorem minWeight_multiplyExtendedCodeEmb [DecidableEq F] {k t : ℕ} (hk : 1 ≤ k)
    {g : Fin k → ι → F} (hli : LinearIndependent F g) (e : Fin t ↪ Fin k)
    {wt : (ι → F) → ℕ} :
    minWeight (extWeight wt) (multiplyExtendedCodeEmb g e) =
      sInf ((fun I : Finset (Fin t) ↦ minWeight wt (subcodeEmb g e I) + I.card) ''
        {I : Finset (Fin t) | subcodeEmb g e I ≠ ⊥}) := by
  let S : Set ℕ :=
    (fun I : Finset (Fin t) ↦ minWeight wt (subcodeEmb g e I) + I.card) ''
      {I : Finset (Fin t) | subcodeEmb g e I ≠ ⊥}
  have hSne : S.Nonempty :=
    ⟨_, ⟨Finset.univ, subcodeEmb_univ_ne_bot hk hli e, rfl⟩⟩
  have hCe_ne : multiplyExtendedCodeEmb g e ≠ ⊥ :=
    multiplyExtendedCodeEmb_ne_bot hk hli e
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI_ne, hm_eq⟩ := Nat.sInf_mem hSne
    rw [← hm_eq]
    obtain ⟨d, hd_mem, hd_ne, hwt_d⟩ := exists_mem_ne_zero_wt_eq_minWeight wt hI_ne
    rw [subcodeEmb_def, mem_span_image_iff_exists_sum] at hd_mem
    rcases hd_mem with ⟨a, ha, rfl⟩
    let c : ι ⊕ Fin t → F := a ᵥ* multiplyExtendedMatrixEmb g e
    have hc_mem : c ∈ multiplyExtendedCodeEmb g e :=
      Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩
    have hc_inl : c ∘ Sum.inl = ∑ s : Fin k, a s • g s :=
      vecMul_multiplyExtendedMatrixEmb_inl g e a
    have hc_ne : c ≠ 0 := fun h0 ↦ hd_ne (by simp [← hc_inl, h0])
    let J : Finset (Fin t) := Finset.univ.filter fun j : Fin t ↦ a (e j) ≠ 0
    have hJ_sub : J ⊆ I := by
      intro j hj
      rw [Finset.mem_filter] at hj
      by_contra hjI
      have hej : e j ∉ subcodeIndexSetEmb e I := by
        rwa [apply_mem_subcodeIndexSetEmb]
      exact hj.2 (ha (e j) hej)
    calc
      minWeight (extWeight wt) (multiplyExtendedCodeEmb g e)
        ≤ extWeight wt c := minWeight_le hc_mem hc_ne
      _ = wt (c ∘ Sum.inl) + J.card := by
          rw [extWeight_apply, hammingNorm_vecMul_multiplyExtendedMatrixEmb_inr]
      _ = minWeight wt (subcodeEmb g e I) + J.card := by
          rw [hc_inl, hwt_d]
      _ ≤ minWeight wt (subcodeEmb g e I) + I.card :=
          Nat.add_le_add_left (Finset.card_le_card hJ_sub) _
  · rw [le_minWeight_iff hCe_ne]
    intro c hc hc0
    rcases Matrix.mem_generatedBy_iff.mp hc with ⟨a, rfl⟩
    let I : Finset (Fin t) := Finset.univ.filter fun j : Fin t ↦ a (e j) ≠ 0
    have hinl_mem : (a ᵥ* multiplyExtendedMatrixEmb g e) ∘ Sum.inl ∈ subcodeEmb g e I :=
      vecMul_multiplyExtendedMatrixEmb_inl_mem_subcodeEmb g e a
    have hinl_ne : (a ᵥ* multiplyExtendedMatrixEmb g e) ∘ Sum.inl ≠ 0 :=
      vecMul_multiplyExtendedMatrixEmb_inl_ne_zero hli e hc0
    have hI_ne : subcodeEmb g e I ≠ ⊥ := fun hbot ↦
      hinl_ne ((Submodule.mem_bot F).mp (hbot ▸ hinl_mem))
    calc
      sInf S ≤ minWeight wt (subcodeEmb g e I) + I.card :=
        Nat.sInf_le ⟨I, hI_ne, rfl⟩
      _ ≤ wt ((a ᵥ* multiplyExtendedMatrixEmb g e) ∘ Sum.inl) + I.card :=
        Nat.add_le_add_right (minWeight_le hinl_mem hinl_ne) _
      _ = extWeight wt (a ᵥ* multiplyExtendedMatrixEmb g e) := by
        rw [extWeight_apply, hammingNorm_vecMul_multiplyExtendedMatrixEmb_inr]

/-- **Theorem 1** (`\label{th multiply extended}`, `main.tex:142-176`, canonical first-$t$-rows
form):
$$
  d_e(\mathcal{C}_e) = \min \{ d(\mathcal{C}_I) + |I| \mid I \subseteq [t],\,
    \mathcal{C}_I \neq \{0\} \}.
$$ -/
theorem minWeight_multiplyExtendedCode [DecidableEq F] {k : ℕ} (hk : 1 ≤ k)
    {g : Fin k → ι → F} (hli : LinearIndependent F g) (t : ℕ) (ht : t ≤ k)
    {wt : (ι → F) → ℕ} :
    minWeight (extWeight wt) (multiplyExtendedCode g t ht) =
      sInf ((fun I : Finset (Fin t) ↦ minWeight wt (subcodeI g t ht I) + I.card) ''
        {I : Finset (Fin t) | subcodeI g t ht I ≠ ⊥}) :=
  minWeight_multiplyExtendedCodeEmb hk hli (Fin.castLEEmb ht)

/-- **Theorem 1** (`\label{th multiply extended}`, `main.tex:154`, all-$I \subseteq [t]$ formula
using `subcodeDist` under `SatisfiesSingletonBound wt`, general embedding version):
$$
  d_e(\mathcal{C}_e) = \min_{I \subseteq [t]} (d_I + |I|).
$$ -/
theorem subcodeDist_multiplyExtendedCodeEmb [Fintype ι] [DecidableEq F] {k t : ℕ} (hk : 1 ≤ k)
    {g : Fin k → ι → F} (hli : LinearIndependent F g) (e : Fin t ↪ Fin k)
    {wt : (ι → F) → ℕ} (hs : SatisfiesSingletonBound wt) :
    minWeight (extWeight wt) (multiplyExtendedCodeEmb g e) =
      Finset.inf' Finset.univ Finset.univ_nonempty
        (fun I : Finset (Fin t) ↦ subcodeDist wt (subcodeEmb g e I) + I.card) := by
  rw [minWeight_multiplyExtendedCodeEmb hk hli e]
  let S : Set ℕ :=
    (fun I : Finset (Fin t) ↦ minWeight wt (subcodeEmb g e I) + I.card) ''
      {I : Finset (Fin t) | subcodeEmb g e I ≠ ⊥}
  have hSne : S.Nonempty :=
    ⟨_, ⟨Finset.univ, subcodeEmb_univ_ne_bot hk hli e, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · change sInf S ≤ _
    rw [Finset.le_inf'_iff]
    intro I _
    by_cases hI : subcodeEmb g e I = ⊥
    · obtain ⟨htk, rfl⟩ := (subcodeEmb_eq_bot_iff hli e I).mp hI
      rw [hI, subcodeDist_bot, Finset.card_empty, add_zero]
      have huniv_ne : subcodeEmb g e Finset.univ ≠ ⊥ := subcodeEmb_univ_ne_bot hk hli e
      have hle_univ :
          sInf S ≤ minWeight wt (subcodeEmb g e Finset.univ) +
            (Finset.univ : Finset (Fin t)).card :=
        Nat.sInf_le ⟨Finset.univ, huniv_ne, rfl⟩
      have hsing := (satisfiesSingletonBound_iff wt).mp hs (subcodeEmb g e Finset.univ) huniv_ne
      have hfin := finrank_subcodeEmb hli e Finset.univ
      rw [Finset.card_univ, Fintype.card_fin] at hle_univ hfin
      omega
    · rw [subcodeDist_of_ne_bot wt hI]
      exact Nat.sInf_le ⟨I, hI, rfl⟩
  · change _ ≤ sInf S
    obtain ⟨I, hI_ne, hm_eq⟩ := Nat.sInf_mem hSne
    dsimp only at hm_eq
    rw [← hm_eq, ← subcodeDist_of_ne_bot wt hI_ne]
    exact Finset.inf'_le
      (fun J : Finset (Fin t) ↦ subcodeDist wt (subcodeEmb g e J) + J.card)
      (Finset.mem_univ I)

/-- **Theorem 1** (`\label{th multiply extended}`, `main.tex:154`, all-$I \subseteq [t]$ formula
using `subcodeDist` under `SatisfiesSingletonBound wt`, canonical first-$t$-rows version):
$$
  d_e(\mathcal{C}_e) = \min_{I \subseteq [t]} (d_I + |I|).
$$ -/
theorem subcodeDist_multiplyExtendedCode [Fintype ι] [DecidableEq F] {k : ℕ} (hk : 1 ≤ k)
    {g : Fin k → ι → F} (hli : LinearIndependent F g) (t : ℕ) (ht : t ≤ k)
    {wt : (ι → F) → ℕ} (hs : SatisfiesSingletonBound wt) :
    minWeight (extWeight wt) (multiplyExtendedCode g t ht) =
      Finset.inf' Finset.univ Finset.univ_nonempty
        (fun I : Finset (Fin t) ↦ subcodeDist wt (subcodeI g t ht I) + I.card) :=
  subcodeDist_multiplyExtendedCodeEmb hk hli (Fin.castLEEmb ht) hs

/-! ### Corollary 1: Singleton-Bound Attainment for Multiply Extended Codes (`main.tex:180-195`) -/

/-- **Corollary 1** (`\label{cor multiply singleton}`, `main.tex:180-195`, general embedding
version): the multiply extended code $\mathcal{C}_e$ attains the Singleton bound for $d_e$ if and
only if every subcode $\mathcal{C}_I$ ($I \subseteq [t]$) attains the Singleton bound for $d$
(using the Singleton-normalized convention `AttainsSingletonBoundOrBot` when
$\mathcal{C}_I = \{0\}$). -/
theorem attainsSingletonBound_multiplyExtendedCodeEmb_iff [Fintype ι] [DecidableEq F]
    {k t : ℕ} (hk : 1 ≤ k) {g : Fin k → ι → F} (hli : LinearIndependent F g) (e : Fin t ↪ Fin k)
    {wt : (ι → F) → ℕ} (hwt : IsWeightFn wt) (hs : SatisfiesSingletonBound wt) :
    AttainsSingletonBound (extWeight wt) (multiplyExtendedCodeEmb g e) ↔
      ∀ I : Finset (Fin t), AttainsSingletonBoundOrBot wt (subcodeEmb g e I) := by
  have hCe_ne : multiplyExtendedCodeEmb g e ≠ ⊥ :=
    multiplyExtendedCodeEmb_ne_bot hk hli e
  have hfin_Ce : Module.finrank F (multiplyExtendedCodeEmb g e) = k :=
    finrank_multiplyExtendedCodeEmb hli e
  have htk : t ≤ k := by
    simpa using Finset.card_le_card (Finset.subset_univ (Finset.univ.map e))
  have hkn : k ≤ Fintype.card ι := by
    have hcard := hli.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using hcard
  rw [attainsSingletonBound_iff_minWeight_eq (isWeightFn_extWeight hwt) hCe_ne,
    subcodeDist_multiplyExtendedCodeEmb hk hli e hs, hfin_Ce, Fintype.card_sum, Fintype.card_fin]
  have hbound : ∀ I : Finset (Fin t),
      subcodeDist wt (subcodeEmb g e I) + I.card ≤ Fintype.card ι + t - k + 1 := by
    intro I
    have hle := hs.subcodeDist_le (subcodeEmb g e I)
    have hfinI := finrank_subcodeEmb hli e I
    have hIcard : I.card ≤ t := by
      simpa using Finset.card_le_univ I
    rw [hfinI] at hle
    omega
  constructor
  · intro heq I
    rw [attainsSingletonBoundOrBot_iff, finrank_subcodeEmb hli e I]
    have hle_inf :
        Fintype.card ι + t - k + 1 ≤ subcodeDist wt (subcodeEmb g e I) + I.card := by
      rw [← heq]
      exact Finset.inf'_le
        (fun J : Finset (Fin t) ↦ subcodeDist wt (subcodeEmb g e J) + J.card)
        (Finset.mem_univ I)
    have hIcard : I.card ≤ t := by
      simpa using Finset.card_le_univ I
    have hIbound := hbound I
    omega
  · intro hall
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le
        (fun J : Finset (Fin t) ↦ subcodeDist wt (subcodeEmb g e J) + J.card)
        (Finset.mem_univ (Finset.univ : Finset (Fin t)))).trans (hbound Finset.univ)
    · rw [Finset.le_inf'_iff]
      intro I _
      have hI := (attainsSingletonBoundOrBot_iff wt (subcodeEmb g e I)).mp (hall I)
      rw [finrank_subcodeEmb hli e I] at hI
      have hIcard : I.card ≤ t := by
        simpa using Finset.card_le_univ I
      omega

/-- **Corollary 1** (`\label{cor multiply singleton}`, `main.tex:180-195`, canonical
first-$t$-rows version): $\mathcal{C}_e$ attains the Singleton bound for $d_e$ if and only if
every $\mathcal{C}_I$ ($I \subseteq [t]$) attains the Singleton bound for $d$. -/
theorem attainsSingletonBound_multiplyExtendedCode_iff [Fintype ι] [DecidableEq F]
    {k : ℕ} (hk : 1 ≤ k) {g : Fin k → ι → F} (hli : LinearIndependent F g)
    (t : ℕ) (ht : t ≤ k) {wt : (ι → F) → ℕ} (hwt : IsWeightFn wt)
    (hs : SatisfiesSingletonBound wt) :
    AttainsSingletonBound (extWeight wt) (multiplyExtendedCode g t ht) ↔
      ∀ I : Finset (Fin t), AttainsSingletonBoundOrBot wt (subcodeI g t ht I) :=
  attainsSingletonBound_multiplyExtendedCodeEmb_iff hk hli (Fin.castLEEmb ht) hwt hs

/-- **Corollary 1** (`\label{cor multiply singleton}`, `main.tex:180-195`, nonzero-subcode
general embedding version): $\mathcal{C}_e$ attains the Singleton bound for $d_e$ if and only if
every nonzero subcode $\mathcal{C}_I$ ($I \subseteq [t]$, $\mathcal{C}_I \neq \{0\}$) attains the
Singleton bound for $d$. -/
theorem attainsSingletonBound_multiplyExtendedCodeEmb_iff_ne_bot [Fintype ι] [DecidableEq F]
    {k t : ℕ} (hk : 1 ≤ k) {g : Fin k → ι → F} (hli : LinearIndependent F g) (e : Fin t ↪ Fin k)
    {wt : (ι → F) → ℕ} (hwt : IsWeightFn wt) (hs : SatisfiesSingletonBound wt) :
    AttainsSingletonBound (extWeight wt) (multiplyExtendedCodeEmb g e) ↔
      ∀ I : Finset (Fin t), subcodeEmb g e I ≠ ⊥ →
        AttainsSingletonBound wt (subcodeEmb g e I) := by
  rw [attainsSingletonBound_multiplyExtendedCodeEmb_iff hk hli e hwt hs]
  constructor
  · intro hall I hI
    exact (attainsSingletonBoundOrBot_iff_of_ne_bot hwt hI).mp (hall I)
  · intro hall I
    by_cases hI : subcodeEmb g e I = ⊥
    · rw [hI]
      exact attainsSingletonBoundOrBot_bot wt
    · exact (attainsSingletonBoundOrBot_iff_of_ne_bot hwt hI).mpr (hall I hI)

/-- **Corollary 1** (`\label{cor multiply singleton}`, `main.tex:180-195`, nonzero-subcode
canonical first-$t$-rows version): $\mathcal{C}_e$ attains the Singleton bound for $d_e$ if and
only if every nonzero subcode $\mathcal{C}_I$ attains the Singleton bound for $d$. -/
theorem attainsSingletonBound_multiplyExtendedCode_iff_ne_bot [Fintype ι] [DecidableEq F]
    {k : ℕ} (hk : 1 ≤ k) {g : Fin k → ι → F} (hli : LinearIndependent F g)
    (t : ℕ) (ht : t ≤ k) {wt : (ι → F) → ℕ} (hwt : IsWeightFn wt)
    (hs : SatisfiesSingletonBound wt) :
    AttainsSingletonBound (extWeight wt) (multiplyExtendedCode g t ht) ↔
      ∀ I : Finset (Fin t), subcodeI g t ht I ≠ ⊥ →
        AttainsSingletonBound wt (subcodeI g t ht I) :=
  attainsSingletonBound_multiplyExtendedCodeEmb_iff_ne_bot hk hli (Fin.castLEEmb ht) hwt hs

/-! ### Remark 1: MDS Specialization and Square Submatrix Invertibility (`main.tex:197-199`) -/

/-- Extending the Hamming weight `hammingNorm` by `extWeight` yields `hammingNorm` on
$F^{\iota \oplus \mathrm{Fin}\,t}$ (`main.tex:198`). -/
theorem extWeight_hammingNorm_eq_hammingNorm [Fintype ι] [DecidableEq F] {t : ℕ}
    (c : ι ⊕ Fin t → F) :
    extWeight (hammingNorm : (ι → F) → ℕ) c = hammingNorm c := by
  simp only [extWeight_apply, hammingNorm, Finset.card_filter, Fintype.sum_sum_type,
    Function.comp_apply]

/-- **Remark 1** (`main.tex:197-199`, subcode MDS form): setting $t = k$ and $d = d_H$, the
systematic multiply extended code $\mathcal{C}_e$ is MDS if and only if every subcode
$\mathcal{C}_I$ ($\varnothing \neq I \subseteq [k]$) is MDS. -/
theorem isMDS_multiplyExtendedCode_self_iff [Fintype ι] [DecidableEq F] {k : ℕ} (hk : 1 ≤ k)
    {g : Fin k → ι → F} (hli : LinearIndependent F g) :
    TauCeti.IsMDS (multiplyExtendedCode g k le_rfl) ↔
      ∀ I : Finset (Fin k), I.Nonempty → TauCeti.IsMDS (subcodeI g k le_rfl I) := by
  have hext : extWeight (t := k) (hammingNorm : (ι → F) → ℕ) = hammingNorm := by
    funext c
    exact extWeight_hammingNorm_eq_hammingNorm c
  rw [← attainsSingletonBound_hammingNorm_iff_isMDS, ← hext,
    attainsSingletonBound_multiplyExtendedCode_iff_ne_bot hk hli k le_rfl
      isWeightFn_hammingNorm satisfiesSingletonBound_hammingNorm]
  refine forall_congr' fun I ↦ ?_
  have hne : subcodeI g k le_rfl I ≠ ⊥ ↔ I.Nonempty := by
    simp [subcodeI_eq_bot_iff hli k le_rfl I, Finset.nonempty_iff_ne_empty]
  rw [hne, attainsSingletonBound_hammingNorm_iff_isMDS]

/-- Helper: when $t = k$, `subcodeIndexSetEmb (Fin.castLEEmb le_rfl) I = I`. -/
private theorem subcodeIndexSetEmb_castLEEmb_self {k : ℕ} (I : Finset (Fin k)) :
    subcodeIndexSetEmb (Fin.castLEEmb le_rfl) I = I := by
  ext s
  simp [subcodeIndexSetEmb]

/-- Helper: the Hamming weight plus the number of zero coordinates equals the ambient length. -/
private theorem hammingNorm_add_card_zero_eq [Fintype ι] [DecidableEq F] (x : ι → F) :
    hammingNorm x + (Finset.univ.filter fun p : ι ↦ x p = 0).card = Fintype.card ι := by
  simp only [hammingNorm, Finset.card_filter, ← Finset.sum_add_distrib]
  calc
    ∑ p : ι, ((if x p ≠ 0 then 1 else 0) + if x p = 0 then 1 else 0)
      = ∑ _p : ι, (1 : ℕ) :=
        Finset.sum_congr rfl fun p _ ↦ by by_cases h : x p = 0 <;> simp [h]
    _ = Fintype.card ι := by simp

/-- **Remark 1** (`main.tex:198`, MacWilliams–Sloane Ch. 11, Thm. 8): setting $t = k$ and
$d = d_H$, the systematic multiply extended code $\mathcal{C}_e$ with generator matrix
$(G \mid I_k)$ is MDS if and only if every square submatrix of $G$ is invertible (has nonzero
determinant). -/
theorem isMDS_multiplyExtendedCode_self_iff_submatrix_det_ne_zero [Fintype ι] [DecidableEq F]
    {k : ℕ} (hk : 1 ≤ k) {g : Fin k → ι → F} (hli : LinearIndependent F g) :
    TauCeti.IsMDS (multiplyExtendedCode g k le_rfl) ↔
      ∀ (m : ℕ) (r : Fin m ↪ Fin k) (c : Fin m ↪ ι),
        (Matrix.of fun i j ↦ g (r i) (c j)).det ≠ 0 := by
  rw [isMDS_multiplyExtendedCode_self_iff hk hli]
  have hkn : k ≤ Fintype.card ι := by
    have hcard := hli.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using hcard
  constructor
  · intro hmds m r c hdet
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      subst hm_eq
      exact hv_ne (Subsingleton.elim v 0)
    let I : Finset (Fin k) := Finset.univ.map r
    have hI_card : I.card = m := by simp [I]
    have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
    have hI_mds := hmds I hI_ne
    have hsub_ne : subcodeI g k le_rfl I ≠ ⊥ := by
      rw [ne_eq, subcodeI_eq_bot_iff hli k le_rfl I]
      intro h
      exact (Finset.nonempty_iff_ne_empty.mp hI_ne) h.2
    have hI_min :
        minWeight hammingNorm (subcodeI g k le_rfl I) = Fintype.card ι - m + 1 := by
      have h := (attainsSingletonBound_hammingNorm_iff_isMDS _).mpr hI_mds
      rw [attainsSingletonBound_iff_minWeight_eq isWeightFn_hammingNorm hsub_ne,
        finrank_subcodeI hli k le_rfl I, hI_card] at h
      simpa using h
    let x : ι → F := ∑ i : Fin m, v i • g (r i)
    have hx_mem : x ∈ subcodeI g k le_rfl I := by
      rw [subcodeI_def, subcodeEmb_def, subcodeIndexSetEmb_castLEEmb_self]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨r i, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩), rfl⟩
    have hx_ne : x ≠ 0 := by
      intro hx0
      have hli_r : LinearIndependent F (fun i : Fin m ↦ g (r i)) := hli.comp r r.injective
      apply hv_ne
      ext i
      exact Fintype.linearIndependent_iff.mp hli_r v hx0 i
    have hx_wt_ge : Fintype.card ι - m + 1 ≤ hammingNorm x := by
      rw [← hI_min]
      exact minWeight_le hx_mem hx_ne
    have hx_zero : ∀ j : Fin m, x (c j) = 0 := by
      intro j
      have hj := congrFun hv_mul j
      simpa [x, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    have hsub_zero :
        Finset.univ.map c ⊆ Finset.univ.filter fun p : ι ↦ x p = 0 := by
      intro p hp
      rcases Finset.mem_map.mp hp with ⟨j, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_zero j⟩
    have hcard_zero : m ≤ (Finset.univ.filter fun p : ι ↦ x p = 0).card := by
      simpa using Finset.card_le_card hsub_zero
    have hsum := hammingNorm_add_card_zero_eq x
    have hm_le : m ≤ Fintype.card ι := by
      have : I.card ≤ k := by simpa using Finset.card_le_univ I
      omega
    omega
  · intro hdet I hI_ne
    have hsub_ne : subcodeI g k le_rfl I ≠ ⊥ := by
      rw [ne_eq, subcodeI_eq_bot_iff hli k le_rfl I]
      intro h
      exact (Finset.nonempty_iff_ne_empty.mp hI_ne) h.2
    rw [← attainsSingletonBound_hammingNorm_iff_isMDS,
      attainsSingletonBound_iff_minWeight_eq isWeightFn_hammingNorm hsub_ne]
    have hfinI : Module.finrank F (subcodeI g k le_rfl I) = I.card := by
      rw [finrank_subcodeI hli k le_rfl I]
      omega
    rw [hfinI]
    refine le_antisymm ?_ ?_
    · simpa [hfinI] using satisfiesSingletonBound_hammingNorm.minWeight_le hsub_ne
    · rw [le_minWeight_iff hsub_ne]
      intro x hx_mem hx_ne
      by_contra hlt
      push Not at hlt
      have hsum := hammingNorm_add_card_zero_eq x
      have hI_le_n : I.card ≤ Fintype.card ι := by
        have : I.card ≤ k := by simpa using Finset.card_le_univ I
        omega
      let Z : Finset ι := Finset.univ.filter fun p : ι ↦ x p = 0
      have hZ_card : I.card ≤ Z.card := by
        dsimp only [Z]
        omega
      obtain ⟨C, hCZ, hC_card⟩ := Finset.exists_subset_card_eq hZ_card
      let m : ℕ := I.card
      let eI : Fin m ≃ I := (I.equivFinOfCardEq rfl).symm
      let eC : Fin m ≃ C := (C.equivFinOfCardEq hC_card).symm
      let r : Fin m ↪ Fin k := eI.toEmbedding.trans (Function.Embedding.subtype _)
      let c : Fin m ↪ ι := eC.toEmbedding.trans (Function.Embedding.subtype _)
      rw [subcodeI_def, subcodeEmb_def, subcodeIndexSetEmb_castLEEmb_self,
        mem_span_image_iff_exists_sum] at hx_mem
      rcases hx_mem with ⟨a, ha, hax⟩
      let v : Fin m → F := fun i ↦ a (r i)
      have hv_sum : ∑ i : Fin m, v i • g (r i) = x := by
        rw [← hax]
        have hsum_I : ∑ s : Fin k, a s • g s = ∑ s ∈ I, a s • g s := by
          refine (Finset.sum_subset (Finset.subset_univ I) fun s _ hs ↦ ?_).symm
          rw [ha s hs, zero_smul]
        rw [hsum_I, ← Finset.sum_coe_sort I fun s : Fin k ↦ a s • g s]
        exact Equiv.sum_comp eI (fun s : I ↦ a s.1 • g s.1)
      have hv_ne : v ≠ 0 := by
        intro hv0
        apply hx_ne
        rw [← hv_sum]
        simp [hv0]
      have hv_mul : v ᵥ* (Matrix.of fun i j ↦ g (r i) (c j)) = 0 := by
        ext j
        have hcj : c j ∈ Z := hCZ (eC j).2
        have hxc : x (c j) = 0 := (Finset.mem_filter.mp hcj).2
        have hval : (∑ i : Fin m, v i • g (r i)) (c j) = 0 := by
          rw [hv_sum, hxc]
        simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hval
      exact hdet m r c (Matrix.exists_vecMul_eq_zero_iff.mp ⟨v, hv_ne, hv_mul⟩)

/-! ### Inclusion Lattice of Subcodes (`main.tex:201-208`) -/

/-- Helper: `subcodeIndexSetEmb` commutes with union. -/
private theorem subcodeIndexSetEmb_union {k t : ℕ} (e : Fin t ↪ Fin k)
    (I J : Finset (Fin t)) :
    subcodeIndexSetEmb e (I ∪ J) = subcodeIndexSetEmb e I ∪ subcodeIndexSetEmb e J := by
  ext s
  simp only [mem_subcodeIndexSetEmb, Finset.map_union, Finset.mem_union]
  tauto

/-- Helper: `subcodeIndexSetEmb` commutes with intersection. -/
private theorem subcodeIndexSetEmb_inter {k t : ℕ} (e : Fin t ↪ Fin k)
    (I J : Finset (Fin t)) :
    subcodeIndexSetEmb e (I ∩ J) = subcodeIndexSetEmb e I ∩ subcodeIndexSetEmb e J := by
  ext s
  simp only [mem_subcodeIndexSetEmb, Finset.mem_inter, Finset.mem_map]
  constructor
  · rintro (⟨j, ⟨hjI, hjJ⟩, rfl⟩ | hnot)
    · exact ⟨Or.inl ⟨j, hjI, rfl⟩, Or.inl ⟨j, hjJ, rfl⟩⟩
    · exact ⟨Or.inr hnot, Or.inr hnot⟩
  · rintro ⟨⟨j₁, hj₁, rfl⟩ | hnot₁, ⟨j₂, hj₂, heq⟩ | hnot₂⟩
    · have hj : j₁ = j₂ := e.injective heq.symm
      exact Or.inl ⟨j₁, ⟨hj₁, hj ▸ hj₂⟩, rfl⟩
    · exact Or.inr hnot₂
    · exact Or.inr hnot₁
    · exact Or.inr hnot₁

/-- Helper: `subcodeIndexSetEmb` reflects and preserves subset inclusion. -/
private theorem subcodeIndexSetEmb_subset_iff {k t : ℕ} (e : Fin t ↪ Fin k)
    (I J : Finset (Fin t)) :
    subcodeIndexSetEmb e I ⊆ subcodeIndexSetEmb e J ↔ I ⊆ J := by
  constructor
  · intro hsub j hj
    exact (apply_mem_subcodeIndexSetEmb e J j).mp
      (hsub ((apply_mem_subcodeIndexSetEmb e I j).mpr hj))
  · intro hsub s hs
    rw [mem_subcodeIndexSetEmb] at hs ⊢
    rcases hs with hs | hs
    · rcases Finset.mem_map.mp hs with ⟨j, hj, rfl⟩
      exact Or.inl (Finset.mem_map.mpr ⟨j, hsub hj, rfl⟩)
    · exact Or.inr hs

/-- The subcodes $\mathcal{C}_I$ satisfy $\mathcal{C}_{I \cup J} = \mathcal{C}_I + \mathcal{C}_J$
(`main.tex:201-208`). -/
theorem subcodeEmb_sup {k t : ℕ} (g : Fin k → ι → F) (e : Fin t ↪ Fin k)
    (I J : Finset (Fin t)) :
    subcodeEmb g e (I ∪ J) = subcodeEmb g e I ⊔ subcodeEmb g e J := by
  rw [subcodeEmb_def, subcodeEmb_def, subcodeEmb_def, subcodeIndexSetEmb_union,
    Finset.coe_union, Set.image_union, Submodule.span_union]

/-- Under `LinearIndependent F g`, the subcodes $\mathcal{C}_I$ satisfy
$\mathcal{C}_{I \cap J} = \mathcal{C}_I \cap \mathcal{C}_J$ (`main.tex:201-208`). -/
theorem subcodeEmb_inf {k t : ℕ} {g : Fin k → ι → F} (hli : LinearIndependent F g)
    (e : Fin t ↪ Fin k) (I J : Finset (Fin t)) :
    subcodeEmb g e (I ∩ J) = subcodeEmb g e I ⊓ subcodeEmb g e J := by
  rw [subcodeEmb_def, subcodeEmb_def, subcodeEmb_def, subcodeIndexSetEmb_inter,
    span_image_inf_span_image hli]

/-- Under `LinearIndependent F g`, $\mathcal{C}_I \subseteq \mathcal{C}_J \iff I \subseteq J$
(`main.tex:201-208`). -/
theorem subcodeEmb_le_iff {k t : ℕ} {g : Fin k → ι → F} (hli : LinearIndependent F g)
    (e : Fin t ↪ Fin k) (I J : Finset (Fin t)) :
    subcodeEmb g e I ≤ subcodeEmb g e J ↔ I ⊆ J := by
  rw [subcodeEmb_def, subcodeEmb_def, span_image_le_span_image_iff hli,
    subcodeIndexSetEmb_subset_iff]

/-- Under `LinearIndependent F g`, the map $I \mapsto \mathcal{C}_I$ is injective
(`main.tex:201-208`). -/
theorem subcodeEmb_injective {k t : ℕ} {g : Fin k → ι → F} (hli : LinearIndependent F g)
    (e : Fin t ↪ Fin k) :
    Function.Injective (subcodeEmb g e) := by
  intro I J h
  exact Finset.Subset.antisymm ((subcodeEmb_le_iff hli e I J).mp h.le)
    ((subcodeEmb_le_iff hli e J I).mp h.ge)

/-- Canonical first-$t$-rows form:
$\mathcal{C}_{I \cup J} = \mathcal{C}_I + \mathcal{C}_J$ (`main.tex:201-208`). -/
theorem subcodeI_sup {k : ℕ} (g : Fin k → ι → F) (t : ℕ) (ht : t ≤ k)
    (I J : Finset (Fin t)) :
    subcodeI g t ht (I ∪ J) = subcodeI g t ht I ⊔ subcodeI g t ht J :=
  subcodeEmb_sup g (Fin.castLEEmb ht) I J

/-- Canonical first-$t$-rows form: under `LinearIndependent F g`,
$\mathcal{C}_{I \cap J} = \mathcal{C}_I \cap \mathcal{C}_J$ (`main.tex:201-208`). -/
theorem subcodeI_inf {k : ℕ} {g : Fin k → ι → F} (hli : LinearIndependent F g)
    (t : ℕ) (ht : t ≤ k) (I J : Finset (Fin t)) :
    subcodeI g t ht (I ∩ J) = subcodeI g t ht I ⊓ subcodeI g t ht J :=
  subcodeEmb_inf hli (Fin.castLEEmb ht) I J

/-- Canonical first-$t$-rows form: under `LinearIndependent F g`,
$\mathcal{C}_I \subseteq \mathcal{C}_J \iff I \subseteq J$ (`main.tex:201-208`). -/
theorem subcodeI_le_iff {k : ℕ} {g : Fin k → ι → F} (hli : LinearIndependent F g)
    (t : ℕ) (ht : t ≤ k) (I J : Finset (Fin t)) :
    subcodeI g t ht I ≤ subcodeI g t ht J ↔ I ⊆ J :=
  subcodeEmb_le_iff hli (Fin.castLEEmb ht) I J

/-- Canonical first-$t$-rows form: under `LinearIndependent F g`, the map $I \mapsto \mathcal{C}_I$
is injective (`main.tex:201-208`). -/
theorem subcodeI_injective {k : ℕ} {g : Fin k → ι → F} (hli : LinearIndependent F g)
    (t : ℕ) (ht : t ≤ k) :
    Function.Injective (subcodeI g t ht) :=
  subcodeEmb_injective hli (Fin.castLEEmb ht)

/-! ### Proposition 1: Dual Lattice of Linear Codes (`main.tex:215-222`) -/

/-- A family of linear codes $\mathcal{C}_I \le F^\iota$ ($I \subseteq [t]$) is a lattice
embedding (a lattice isomorphism onto its image) if $I \mapsto \mathcal{C}_I$ is injective and
preserves joins ($\cup \mapsto +$) and meets ($\cap \mapsto \cap$) (`main.tex:215-217`). -/
structure IsCodeLatticeEmbedding {t : ℕ} (C : Finset (Fin t) → TauCeti.LinearCode F ι) :
    Prop where
  injective : Function.Injective C
  map_union : ∀ I J : Finset (Fin t), C (I ∪ J) = C I ⊔ C J
  map_inter : ∀ I J : Finset (Fin t), C (I ∩ J) = C I ⊓ C J

/-- A lattice embedding of linear codes preserves and reflects inclusion:
$\mathcal{C}_I \le \mathcal{C}_J \iff I \subseteq J$. -/
theorem IsCodeLatticeEmbedding.le_iff {t : ℕ} {C : Finset (Fin t) → TauCeti.LinearCode F ι}
    (hC : IsCodeLatticeEmbedding C) (I J : Finset (Fin t)) :
    C I ≤ C J ↔ I ⊆ J := by
  constructor
  · intro hle
    have hsup : C (I ∪ J) = C J := by
      rw [hC.map_union, sup_eq_right.mpr hle]
    exact Finset.union_eq_right.mp (hC.injective hsup)
  · intro hsub
    have hsup : C I ⊔ C J = C J := by
      rw [← hC.map_union, Finset.union_eq_right.mpr hsub]
    exact sup_eq_right.mp hsup

/-- Under `LinearIndependent F g`, the subcode family `subcodeEmb g e` is a lattice embedding
(`main.tex:201-208`). -/
theorem isCodeLatticeEmbedding_subcodeEmb {k t : ℕ} {g : Fin k → ι → F}
    (hli : LinearIndependent F g) (e : Fin t ↪ Fin k) :
    IsCodeLatticeEmbedding (subcodeEmb g e) where
  injective := subcodeEmb_injective hli e
  map_union := subcodeEmb_sup g e
  map_inter := subcodeEmb_inf hli e

/-- Under `LinearIndependent F g`, the canonical subcode family `subcodeI g t ht` is a lattice
embedding (`main.tex:201-208`). -/
theorem isCodeLatticeEmbedding_subcodeI {k : ℕ} {g : Fin k → ι → F}
    (hli : LinearIndependent F g) (t : ℕ) (ht : t ≤ k) :
    IsCodeLatticeEmbedding (subcodeI g t ht) :=
  isCodeLatticeEmbedding_subcodeEmb hli (Fin.castLEEmb ht)

/-- The dual code family $\mathcal{D}_I = (\mathcal{C}_{I^c})^\perp \le F^\iota$ for
$I \subseteq [t]$ (`main.tex:216`). -/
def dualCodeFamily [Fintype ι] {t : ℕ} (C : Finset (Fin t) → TauCeti.LinearCode F ι)
    (I : Finset (Fin t)) : TauCeti.LinearCode F ι :=
  Submodule.euclideanDual (C Iᶜ)

/-- Evaluation equation for `dualCodeFamily`. -/
@[simp]
theorem dualCodeFamily_apply [Fintype ι] {t : ℕ}
    (C : Finset (Fin t) → TauCeti.LinearCode F ι) (I : Finset (Fin t)) :
    dualCodeFamily C I = Submodule.euclideanDual (C Iᶜ) := by rfl

/-- Taking the dual code family twice recovers the original family. -/
@[simp]
theorem dualCodeFamily_dualCodeFamily [Fintype ι] {t : ℕ}
    (C : Finset (Fin t) → TauCeti.LinearCode F ι) :
    dualCodeFamily (dualCodeFamily C) = C := by
  funext I
  rw [dualCodeFamily_apply, dualCodeFamily_apply, compl_compl,
    Submodule.euclideanDual_euclideanDual]

/-- Join preservation for the dual family:
$\mathcal{D}_{I \cup J} = \mathcal{D}_I + \mathcal{D}_J$ (`main.tex:220`). -/
theorem dualCodeFamily_union [Fintype ι] {t : ℕ}
    {C : Finset (Fin t) → TauCeti.LinearCode F ι} (hC : IsCodeLatticeEmbedding C)
    (I J : Finset (Fin t)) :
    dualCodeFamily C (I ∪ J) = dualCodeFamily C I ⊔ dualCodeFamily C J := by
  rw [dualCodeFamily_apply, dualCodeFamily_apply, dualCodeFamily_apply,
    Finset.compl_union, hC.map_inter, Submodule.euclideanDual_inf]

/-- Meet preservation for the dual family:
$\mathcal{D}_{I \cap J} = \mathcal{D}_I \cap \mathcal{D}_J$ (`main.tex:221`). -/
theorem dualCodeFamily_inter [Fintype ι] {t : ℕ}
    {C : Finset (Fin t) → TauCeti.LinearCode F ι} (hC : IsCodeLatticeEmbedding C)
    (I J : Finset (Fin t)) :
    dualCodeFamily C (I ∩ J) = dualCodeFamily C I ⊓ dualCodeFamily C J := by
  rw [dualCodeFamily_apply, dualCodeFamily_apply, dualCodeFamily_apply,
    Finset.compl_inter, hC.map_union, Submodule.euclideanDual_sup]

/-- Order isomorphism property for the dual family:
$\mathcal{D}_I \le \mathcal{D}_J \iff I \subseteq J$. -/
theorem dualCodeFamily_le_iff [Fintype ι] {t : ℕ}
    {C : Finset (Fin t) → TauCeti.LinearCode F ι} (hC : IsCodeLatticeEmbedding C)
    (I J : Finset (Fin t)) :
    dualCodeFamily C I ≤ dualCodeFamily C J ↔ I ⊆ J := by
  rw [dualCodeFamily_apply, dualCodeFamily_apply, Submodule.euclideanDual_le_euclideanDual_iff,
    hC.le_iff, Finset.compl_subset_compl]

/-- Injectivity of the dual code family $I \mapsto (\mathcal{C}_{I^c})^\perp$. -/
theorem dualCodeFamily_injective [Fintype ι] {t : ℕ}
    {C : Finset (Fin t) → TauCeti.LinearCode F ι} (hC : IsCodeLatticeEmbedding C) :
    Function.Injective (dualCodeFamily C) := by
  intro I J h
  exact compl_injective (hC.injective (Submodule.euclideanDual_injective h))

/-- **Proposition 1** (`\label{prop dual lattice}`, `main.tex:215-222`): if
$I \mapsto \mathcal{C}_I$ ($I \subseteq [t]$) is a lattice isomorphism onto its image, then so is
the dual family $I \mapsto \mathcal{D}_I = (\mathcal{C}_{I^c})^\perp$. -/
theorem isCodeLatticeEmbedding_dualCodeFamily [Fintype ι] {t : ℕ}
    {C : Finset (Fin t) → TauCeti.LinearCode F ι} (hC : IsCodeLatticeEmbedding C) :
    IsCodeLatticeEmbedding (dualCodeFamily C) where
  injective := dualCodeFamily_injective hC
  map_union := dualCodeFamily_union hC
  map_inter := dualCodeFamily_inter hC

/-- Equivalence form of **Proposition 1** (`\label{prop dual lattice}`, `main.tex:215-222`):
the dual family $I \mapsto (\mathcal{C}_{I^c})^\perp$ is a lattice isomorphism onto its image if
and only if $I \mapsto \mathcal{C}_I$ is. -/
theorem isCodeLatticeEmbedding_dualCodeFamily_iff [Fintype ι] {t : ℕ}
    (C : Finset (Fin t) → TauCeti.LinearCode F ι) :
    IsCodeLatticeEmbedding (dualCodeFamily C) ↔ IsCodeLatticeEmbedding C := by
  refine ⟨fun h ↦ ?_, isCodeLatticeEmbedding_dualCodeFamily⟩
  simpa [dualCodeFamily_dualCodeFamily] using isCodeLatticeEmbedding_dualCodeFamily h

end Papers.arxiv_2212_05528
