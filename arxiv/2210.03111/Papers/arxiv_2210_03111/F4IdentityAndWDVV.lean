module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maali Alkadhem, Misha Feigin,
   "Commutativity equations and their trigonometric solutions", arXiv:2210.03111,
   https://arxiv.org/abs/2210.03111, DOI: https://doi.org/10.1098/rspa.2024.0168. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03111.RestrictionIdentityField

/-!
# Explicit Identity Field for $F_4^+$ and Metric WDVV Equations (Section 8)

Formalizes **Proposition 8.3** (`\label{e for F4.new formula}`, `main.tex:2575-2598`), **Theorem
8.4** (`\label{WDVV and comm for F4 and restrictions}`, `main.tex:2607-2611`), and the
Weyl-reflection cosine Fourier proof of identity `\eqref{new identity for e}` (`main.tex:2685`) for
$F_4^+$ ($r = -2q \neq 0$ and $r = -4q \neq 0$) of Maali Alkadhem and Misha Feigin, *Commutativity
equations and their trigonometric solutions* (`arXiv:2210.03111v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2210_03111

open Filter Topology
open scoped BigOperators Matrix

noncomputable section

section F4CosineFourier

/-- Linear form $(t, x) = \sum_{k=1}^4 t_k x_k = 2 (\frac{1}{2} t, x)$ on `IntQuad`. -/
def quadEval (t : IntQuad) (x : Fin 4 → ℂ) : ℂ :=
  (t.1 : ℂ) * x 0 + (t.2.1 : ℂ) * x 1 + (t.2.2.1 : ℂ) * x 2 + (t.2.2.2 : ℂ) * x 3

theorem two_mul_stdComplexBilin_f4TupleVec (t : IntQuad) (x : Fin 4 → ℂ) :
    2 * stdComplexBilin 4 (f4TupleVec t) x = quadEval t x := by
  rw [stdComplexBilin_apply, Fin.sum_univ_four]
  dsimp [f4TupleVec_def, quadEval]; ring

theorem quadEval_neg (t : IntQuad) (x : Fin 4 → ℂ) :
    quadEval (quadNeg t) x = -quadEval t x := by
  dsimp [quadEval, quadNeg_def]; push_cast; ring

theorem quadEval_sub_zsmul (a b : IntQuad) (m : ℤ) (x : Fin 4 → ℂ) :
    quadEval (quadSub a (quadZsmul m b)) x = quadEval a x - (m : ℂ) * quadEval b x := by
  dsimp [quadEval, quadSub_def, quadZsmul_def]; push_cast; ring

/-- Canonical sign normalization on `IntQuad` identifying $w$ and $-w$ for cosine wavevectors. -/
def canonQuad (w : IntQuad) : IntQuad :=
  if w.1 < 0 then quadNeg w
  else if w.1 = 0 ∧ w.2.1 < 0 then quadNeg w
  else if w.1 = 0 ∧ w.2.1 = 0 ∧ w.2.2.1 < 0 then quadNeg w
  else if w.1 = 0 ∧ w.2.1 = 0 ∧ w.2.2.1 = 0 ∧ w.2.2.2 < 0 then quadNeg w
  else w

theorem cos_quadEval_canonQuad (w : IntQuad) (x : Fin 4 → ℂ) :
    Complex.cos (quadEval (canonQuad w) x) = Complex.cos (quadEval w x) := by
  dsimp [canonQuad]
  split_ifs <;> simp [quadEval_neg, Complex.cos_neg]

/-- Fundamental telescoping identity canceling $\cot B$:
$(\sin U - \sin(U - 2B)) \cot B = \cos U + \cos(U - 2B)$ whenever $\sin B \neq 0$. -/
theorem sin_sub_sin_two_mul_cot {U B : ℂ} (hB : Complex.sin B ≠ 0) :
    (Complex.sin U - Complex.sin (U - 2 * B)) * Complex.cot B =
      Complex.cos U + Complex.cos (U - 2 * B) := by
  rw [Complex.cot_eq_cos_div_sin, ← mul_div_assoc, div_eq_iff hB]
  have hsub : U - 2 * B = U - (B + B) := by ring
  rw [hsub, Complex.sin_sub, Complex.cos_sub, Complex.sin_add, Complex.cos_add]
  linear_combination (Complex.cos U * Complex.sin B - Complex.sin U * Complex.cos B) *
    Complex.sin_sq_add_cos_sq B

theorem two_mul_sin_sq_eq_one_sub_cos_two_mul (z : ℂ) :
    2 * Complex.sin z ^ 2 = 1 - Complex.cos (2 * z) := by
  rw [show 2 * z = z + z by ring, Complex.cos_add]
  linear_combination Complex.sin_sq_add_cos_sq z

/-- Cosine expansion list of $(\sin(2A) - \sin(2A - m \cdot 2B)) \cot B$ for $m \in \{-2, \dots,
2\}$. -/
def f4ReflectCosTerms (a b : IntQuad) (m : ℤ) : List (ℤ × IntQuad) :=
  if m = 0 then []
  else if m = 1 then [(1, a), (1, quadSub a b)]
  else if m = -1 then [(-1, a), (-1, quadSub a (quadZsmul (-1) b))]
  else if m = 2 then [(1, a), (2, quadSub a b), (1, quadSub a (quadZsmul 2 b))]
  else if m = -2 then [(-1, a), (-2, quadSub a (quadZsmul (-1) b)),
    (-1, quadSub a (quadZsmul (-2) b))]
  else []

private lemma f4ReflectCoeff_mem_range :
    ∀ b ∈ f4FullList, ∀ a ∈ f4FullList,
      f4ReflectCoeff b a ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
  decide

private lemma sin_diff_mul_cot_eq_f4ReflectCosTerms {a b : IntQuad}
    (ha : a ∈ f4FullList) (hb : b ∈ f4FullList) {x : Fin 4 → ℂ}
    (hsinB : Complex.sin (stdComplexBilin 4 (f4TupleVec b) x) ≠ 0) :
    (Complex.sin (quadEval a x) - Complex.sin (quadEval (f4ReflectQuad b a) x)) *
        Complex.cot (stdComplexBilin 4 (f4TupleVec b) x) =
      ((f4ReflectCosTerms a b (f4ReflectCoeff b a)).map
        fun p ↦ (p.1 : ℂ) * Complex.cos (quadEval p.2 x)).sum := by
  let m := f4ReflectCoeff b a
  set U := quadEval a x with hU_def
  set B := stdComplexBilin 4 (f4TupleVec b) x
  have h2B : 2 * B = quadEval b x := two_mul_stdComplexBilin_f4TupleVec b x
  have href_eval : quadEval (f4ReflectQuad b a) x = U - (m : ℂ) * (2 * B) := by
    dsimp only [f4ReflectQuad_def]
    rw [quadEval_sub_zsmul, ← hU_def, h2B]
  have hm_mem : m ∈ ([-2, -1, 0, 1, 2] : List ℤ) := f4ReflectCoeff_mem_range b hb a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_mem
  rw [href_eval]
  change (Complex.sin U - Complex.sin (U - (m : ℂ) * (2 * B))) * Complex.cot B =
    ((f4ReflectCosTerms a b m).map fun p ↦ (p.1 : ℂ) * Complex.cos (quadEval p.2 x)).sum
  have hsub1 : quadEval (quadSub a b) x = U - 2 * B := by
    have h := quadEval_sub_zsmul a b 1 x
    simp only [quadZsmul_def, one_mul] at h
    rw [h, ← hU_def, ← h2B]; ring
  rcases hm_mem with hm | hm | hm | hm | hm
  · rw [hm]; dsimp [f4ReflectCosTerms]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have ha1 : quadEval (quadSub a (quadZsmul (-1) b)) x = U + 2 * B := by
      rw [quadEval_sub_zsmul, ← hU_def, ← h2B]; push_cast; ring
    have ha2 : quadEval (quadSub a (quadZsmul (-2) b)) x = U + 4 * B := by
      rw [quadEval_sub_zsmul, ← hU_def, ← h2B]; push_cast; ring
    have hlhs : U - ((-2 : ℤ) : ℂ) * (2 * B) = U + 4 * B := by push_cast; ring
    rw [hlhs, ha1, ha2, ← hU_def]
    have h1 := sin_sub_sin_two_mul_cot (U := U + 2 * B) hsinB
    have h2 := sin_sub_sin_two_mul_cot (U := U + 4 * B) hsinB
    rw [show U + 2 * B - 2 * B = U by ring] at h1
    rw [show U + 4 * B - 2 * B = U + 2 * B by ring] at h2
    push_cast; linear_combination -h1 - h2
  · rw [hm]; dsimp [f4ReflectCosTerms]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have ha1 : quadEval (quadSub a (quadZsmul (-1) b)) x = U + 2 * B := by
      rw [quadEval_sub_zsmul, ← hU_def, ← h2B]; push_cast; ring
    have hlhs : U - ((-1 : ℤ) : ℂ) * (2 * B) = U + 2 * B := by push_cast; ring
    rw [hlhs, ha1, ← hU_def]
    have h1 := sin_sub_sin_two_mul_cot (U := U + 2 * B) hsinB
    rw [show U + 2 * B - 2 * B = U by ring] at h1
    push_cast; linear_combination -h1
  · rw [hm]; dsimp [f4ReflectCosTerms]; simp
  · rw [hm]; dsimp [f4ReflectCosTerms]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hlhs : U - ((1 : ℤ) : ℂ) * (2 * B) = U - 2 * B := by push_cast; ring
    rw [hlhs, hsub1, ← hU_def]; push_cast
    linear_combination sin_sub_sin_two_mul_cot (U := U) hsinB
  · rw [hm]; dsimp [f4ReflectCosTerms]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hsub2 : quadEval (quadSub a (quadZsmul 2 b)) x = U - 4 * B := by
      rw [quadEval_sub_zsmul, ← hU_def, ← h2B]; push_cast; ring
    have hlhs : U - ((2 : ℤ) : ℂ) * (2 * B) = U - 4 * B := by push_cast; ring
    rw [hlhs, hsub1, hsub2, ← hU_def]
    have h1 := sin_sub_sin_two_mul_cot (U := U) hsinB
    have h2 := sin_sub_sin_two_mul_cot (U := U - 2 * B) hsinB
    rw [show U - 2 * B - 2 * B = U - 4 * B by ring] at h2
    push_cast; linear_combination h1 + h2

/-- Canonical wavevector list for the $F_4$ cosine Fourier expansion:
every root-string difference $a - k b$ lies in $\{0\} \cup F_4$. -/
def f4WaveList : List IntQuad :=
  (0, 0, 0, 0) :: f4PosList

private lemma f4WaveList_nodup : f4WaveList.Nodup := by decide

/-- Sum of integer coefficients attached to canonical wavevector `w` in `terms`. -/
def waveCoeff (terms : List (ℤ × IntQuad)) (w : IntQuad) : ℤ :=
  (terms.map fun p ↦ if canonQuad p.2 == w then p.1 else 0).sum

private lemma list_sum_ite_eq_of_nodup {α : Type*} [DecidableEq α] {W : List α}
    (hW : W.Nodup) {u : α} (hu : u ∈ W) (val : ℂ) :
    (W.map fun w ↦ if u = w then val else 0).sum = val := by
  induction W with
  | nil => cases hu
  | cons hd tl ih =>
    rcases List.nodup_cons.mp hW with ⟨hnot, htl⟩
    rcases List.mem_cons.mp hu with rfl | hmem
    · simp only [List.map_cons, List.sum_cons, ↓reduceIte]
      have h0 : (tl.map fun w ↦ if u = w then val else 0).sum = 0 := by
        have hz : (tl.map fun w ↦ if u = w then val else 0) = tl.map fun _ ↦ (0 : ℂ) :=
          List.map_congr_left fun w hw ↦ by
            have hne : u ≠ w := fun heq ↦ hnot (heq ▸ hw)
            simp only [hne, ↓reduceIte]
        rw [hz]; simp
      rw [h0, add_zero]
    · have hne : u ≠ hd := fun heq ↦ hnot (heq ▸ hmem)
      simp only [List.map_cons, List.sum_cons, hne, ↓reduceIte, zero_add]
      exact ih htl hmem

/-- General grouping lemma rewriting any cosine term list supported in `W` onto `W`. -/
theorem sum_cos_quadEval_eq_waveList {W : List IntQuad} (hW : W.Nodup)
    (terms : List (ℤ × IntQuad)) (hmem : ∀ p ∈ terms, canonQuad p.2 ∈ W) (x : Fin 4 → ℂ) :
    (terms.map fun p ↦ (p.1 : ℂ) * Complex.cos (quadEval p.2 x)).sum =
      (W.map fun w ↦ (waveCoeff terms w : ℂ) * Complex.cos (quadEval w x)).sum := by
  induction terms with
  | nil =>
    have hz : (W.map fun w ↦ (waveCoeff [] w : ℂ) * Complex.cos (quadEval w x)) =
        W.map fun _ ↦ (0 : ℂ) :=
      List.map_congr_left fun _ _ ↦ by dsimp [waveCoeff]; simp
    simp [hz]
  | cons hd tl ih =>
    have hhd_mem : canonQuad hd.2 ∈ W := hmem hd List.mem_cons_self
    have htl_mem : ∀ p ∈ tl, canonQuad p.2 ∈ W :=
      fun p hp ↦ hmem p (List.mem_cons_of_mem _ hp)
    simp only [List.map_cons, List.sum_cons, ih htl_mem, ← cos_quadEval_canonQuad hd.2 x]
    have hsplit : (W.map fun w ↦ (waveCoeff (hd :: tl) w : ℂ) * Complex.cos (quadEval w x)) =
        W.map fun w ↦
          (if canonQuad hd.2 = w then (hd.1 : ℂ) * Complex.cos (quadEval w x) else 0) +
            (waveCoeff tl w : ℂ) * Complex.cos (quadEval w x) := by
      refine List.map_congr_left fun w _ ↦ ?_
      dsimp only [waveCoeff]
      simp only [List.map_cons, List.sum_cons, beq_iff_eq, Int.cast_add, Int.cast_ite,
        Int.cast_zero, add_mul, ite_mul, zero_mul]
    rw [hsplit, List.sum_map_add]
    congr 1
    have hite : (W.map fun w ↦
        if canonQuad hd.2 = w then (hd.1 : ℂ) * Complex.cos (quadEval w x) else 0) =
        W.map fun w ↦
          if canonQuad hd.2 = w then
            (hd.1 : ℂ) * Complex.cos (quadEval (canonQuad hd.2) x)
          else 0 :=
      List.map_congr_left fun w _ ↦ by split_ifs with h <;> [rw [h]; rfl]
    rw [hite, list_sum_ite_eq_of_nodup hW hhd_mem]

/-- Scaled integer LHS term list (multiplied by $64 / q^2$) for $F_4^+$ on basis pair $(i, j)$. -/
def f4LHSTerms (wBar wC : IntQuad → ℤ) (i j : Fin 4) : List (ℤ × IntQuad) :=
  f4PosList.flatMap fun b ↦
    f4FullList.flatMap fun a ↦
      let scale : ℤ := wBar a * wC b * quadDot a b * quadCoord b i * quadCoord b j
      (f4ReflectCosTerms a b (f4ReflectCoeff b a)).map fun p ↦ (scale * p.1, p.2)

/-- Scaled integer root weight $c_\alpha / q$ in Case (1) (`r = -2q`) on $F_4$. -/
def f4WeightCase1 (t : IntQuad) : ℤ := if quadDot t t == 4 then -2 else 1
/-- Scaled integer root weight $c_\beta / q$ in Case (2) (`r = -4q`) on $F_4$. -/
def f4WeightCCase2 (t : IntQuad) : ℤ := if quadDot t t == 4 then -4 else 1
/-- Scaled integer auxiliary weight $\bar{c}_\alpha / q$ in Case (2) (`r = -4q`) on $F_4$. -/
def f4WeightBarCase2 (t : IntQuad) : ℤ := if quadDot t t == 4 then -4 else 0

/-- Target cosine Fourier terms for the right-hand side of `(8.5)` on $F_4^+$ in Case (1). -/
def f4RHSTermsCase1 (i j : Fin 4) : List (ℤ × IntQuad) :=
  if i == j then
    f4PosList.flatMap fun a ↦ [(-128 * f4WeightCase1 a, (0, 0, 0, 0)), (128 * f4WeightCase1 a, a)]
  else []

/-- Target cosine Fourier terms for the right-hand side of `(8.5)` on $F_4^+$ in Case (2). -/
def f4RHSTermsCase2 (i j : Fin 4) : List (ℤ × IntQuad) :=
  if i == j then
    (9216, (0, 0, 0, 0)) ::
      (f4PosList.flatMap fun a ↦
        [(128 * f4WeightBarCase2 a, (0, 0, 0, 0)), (-128 * f4WeightBarCase2 a, a)])
  else []

private lemma f4CosTerms_mem_waveList :
    ∀ b ∈ f4FullList, ∀ a ∈ f4FullList,
      ∀ p ∈ f4ReflectCosTerms a b (f4ReflectCoeff b a), canonQuad p.2 ∈ f4WaveList := by
  decide

private lemma f4LHSTerms_mem_waveList (wBar wC : IntQuad → ℤ) (i j : Fin 4) :
    ∀ p ∈ f4LHSTerms wBar wC i j, canonQuad p.2 ∈ f4WaveList := by
  intro p hp
  dsimp [f4LHSTerms] at hp
  rcases List.mem_flatMap.mp hp with ⟨b, hb, hp₁⟩
  rcases List.mem_flatMap.mp hp₁ with ⟨a, ha, hp₂⟩
  rcases List.mem_map.mp hp₂ with ⟨q, hq, rfl⟩
  exact f4CosTerms_mem_waveList b (List.mem_append_left _ hb) a ha q hq

private lemma f4RHSTerms_mem_waveList :
    (∀ i j : Fin 4, ∀ p ∈ f4RHSTermsCase1 i j, canonQuad p.2 ∈ f4WaveList) ∧
    (∀ i j : Fin 4, ∀ p ∈ f4RHSTermsCase2 i j, canonQuad p.2 ∈ f4WaveList) := by
  refine ⟨?_, ?_⟩ <;> decide

private lemma waveCoeff_flatMap {α : Type*} (L : List α) (F : α → List (ℤ × IntQuad))
    (w : IntQuad) :
    waveCoeff (L.flatMap F) w = (L.map fun x ↦ waveCoeff (F x) w).sum := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only [waveCoeff] at ih ⊢
    simp only [List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]

private lemma waveCoeff_scale (s : ℤ) (L : List (ℤ × IntQuad)) (w : IntQuad) :
    waveCoeff (L.map fun p ↦ (s * p.1, p.2)) w = s * waveCoeff L w := by
  induction L with
  | nil => simp [waveCoeff]
  | cons hd tl ih =>
    dsimp [waveCoeff] at ih ⊢
    rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    split_ifs <;> ring

private lemma waveCoeff_zero_fst (L : List (ℤ × IntQuad)) (w : IntQuad) :
    waveCoeff (L.map fun p ↦ ((0 : ℤ), p.2)) w = 0 := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    dsimp [waveCoeff] at ih ⊢
    rw [List.map_cons, List.map_cons, List.sum_cons, ite_self, zero_add, ih]

private def fastReflectCoeff (dbb dab : ℤ) : ℤ :=
  if dbb == 4 then
    if dab == 2 then 1 else if dab == -2 then -1
    else if dab == 4 then 2 else if dab == -4 then -2 else 0
  else
    if dab == 4 then 1 else if dab == -4 then -1
    else if dab == 8 then 2 else if dab == -8 then -2 else 0

private lemma fastReflectCoeff_eq :
    ∀ b ∈ f4PosList, ∀ a ∈ f4FullList,
      fastReflectCoeff (quadDot b b) (quadDot a b) = f4ReflectCoeff b a := by decide

private def vecAdd : List ℤ → List ℤ → List ℤ
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys
  | _, _ => []

private lemma vecAdd_map {α : Type*} (W : List α) (f g : α → ℤ) :
    vecAdd (W.map f) (W.map g) = W.map fun w ↦ f w + g w := by
  induction W with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, vecAdd, ih]

private def fastVecSum (z : List ℤ) : List (List ℤ) → List ℤ
  | v₁ :: v₂ :: v₃ :: v₄ :: v₅ :: v₆ :: v₇ :: v₈ :: tl =>
    vecAdd (vecAdd (vecAdd v₁ v₂) (vecAdd v₃ v₄))
      (vecAdd (vecAdd (vecAdd v₅ v₆) (vecAdd v₇ v₈)) (fastVecSum z tl))
  | [] => z
  | v :: tl => vecAdd v (fastVecSum z tl)

private lemma fastVecSum_map {α β : Type*} (W : List β) :
    ∀ (L : List α) (F : α → β → ℤ),
      fastVecSum (W.map fun _ ↦ 0) (L.map fun x ↦ W.map (F x)) =
        W.map fun w ↦ (L.map fun x ↦ F x w).sum
  | [], _ => rfl
  | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ | [_, _, _, _, _], _
  | [_, _, _, _, _, _], _ | [_, _, _, _, _, _, _], _ => by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      fastVecSum, vecAdd_map]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: tl, F => by
    simp only [List.map_cons, fastVecSum, fastVecSum_map W tl F, vecAdd_map, List.sum_cons]
    exact List.map_congr_left fun _ _ ↦ by ring

private def f4ZeroVec : List ℤ := f4WaveList.map fun _ ↦ 0

private def fastTermsVec (s : ℤ) (terms : List (ℤ × IntQuad)) : List ℤ :=
  fastVecSum f4ZeroVec (terms.map fun p ↦
    let u := canonQuad p.2
    let c := s * p.1
    f4WaveList.map fun w ↦ if u == w then c else 0)

private lemma fastTermsVec_eq (s : ℤ) (terms : List (ℤ × IntQuad)) :
    fastTermsVec s terms = f4WaveList.map fun w ↦ s * waveCoeff terms w := by
  have h := fastVecSum_map f4WaveList terms
    (fun p w ↦ if canonQuad p.2 == w then s * p.1 else 0)
  dsimp only [fastTermsVec, f4ZeroVec]; rw [h]
  refine List.map_congr_left fun w _ ↦ ?_
  have h1 : waveCoeff (terms.map fun p ↦ (s * p.1, p.2)) w =
      (terms.map fun x ↦ if canonQuad x.2 == w then s * x.1 else 0).sum := by
    dsimp only [waveCoeff]; rw [List.map_map]; rfl
  rw [← h1, waveCoeff_scale]

/-- Vectorized cosine wavevector accumulator over `f4WaveList` for fast kernel evaluation. -/
def f4FastWaveVec (wBar wC : IntQuad → ℤ) (i j : Fin 4) : List ℤ :=
  fastVecSum f4ZeroVec (f4PosList.map fun b ↦
    let cb : ℤ := wC b * quadCoord b i * quadCoord b j
    if cb == 0 then f4ZeroVec
    else
      let dbb : ℤ := quadDot b b
      fastVecSum f4ZeroVec (f4FullList.map fun a ↦
        let wb : ℤ := wBar a
        if wb == 0 then f4ZeroVec
        else
          let dab : ℤ := quadDot a b
          if dab == 0 then f4ZeroVec
          else fastTermsVec (wb * cb * dab)
            (f4ReflectCosTerms a b (fastReflectCoeff dbb dab))))

private lemma f4FastWaveVec_eq (wBar wC : IntQuad → ℤ) (i j : Fin 4) :
    f4FastWaveVec wBar wC i j =
      f4WaveList.map (waveCoeff (f4LHSTerms wBar wC i j)) := by
  let innerTerms (b a : IntQuad) : List (ℤ × IntQuad) :=
    let scale : ℤ := wBar a * wC b * quadDot a b * quadCoord b i * quadCoord b j
    (f4ReflectCosTerms a b (f4ReflectCoeff b a)).map fun p ↦ (scale * p.1, p.2)
  have hb_eq : ∀ b ∈ f4PosList,
      (let cb : ℤ := wC b * quadCoord b i * quadCoord b j
       if cb == 0 then f4ZeroVec
       else
         let dbb : ℤ := quadDot b b
         fastVecSum f4ZeroVec (f4FullList.map fun a ↦
           let wb : ℤ := wBar a
           if wb == 0 then f4ZeroVec
           else
             let dab : ℤ := quadDot a b
             if dab == 0 then f4ZeroVec
             else fastTermsVec (wb * cb * dab)
               (f4ReflectCosTerms a b (fastReflectCoeff dbb dab)))) =
      f4WaveList.map fun w ↦ waveCoeff (f4FullList.flatMap (innerTerms b)) w := by
    intro b hb; dsimp only
    by_cases hcb : wC b * quadCoord b i * quadCoord b j = 0
    · simp only [hcb, beq_self_eq_true, ↓reduceIte, f4ZeroVec]
      refine List.map_congr_left fun w _ ↦ ?_
      rw [waveCoeff_flatMap]
      have hz : (f4FullList.map fun a ↦ waveCoeff (innerTerms b a) w) =
          f4FullList.map fun _ ↦ 0 :=
        List.map_congr_left fun a _ ↦ by
          dsimp only [innerTerms]; rw [waveCoeff_scale]
          linear_combination
            waveCoeff (f4ReflectCosTerms a b (f4ReflectCoeff b a)) w * wBar a * quadDot a b * hcb
      rw [hz]; simp
    · simp only [beq_false_of_ne hcb, Bool.false_eq_true, ↓reduceIte]
      have ha_eq : (f4FullList.map fun a ↦
          let wb : ℤ := wBar a
          if wb == 0 then f4ZeroVec
          else
            let dab : ℤ := quadDot a b
            if dab == 0 then f4ZeroVec
            else fastTermsVec (wb * (wC b * quadCoord b i * quadCoord b j) * dab)
              (f4ReflectCosTerms a b (fastReflectCoeff (quadDot b b) dab))) =
          f4FullList.map fun a ↦ f4WaveList.map fun w ↦ waveCoeff (innerTerms b a) w :=
        List.map_congr_left fun a ha ↦ by
          dsimp only [innerTerms]
          by_cases hwb : wBar a = 0
          · simp only [hwb, beq_self_eq_true, ↓reduceIte, f4ZeroVec, zero_mul, waveCoeff_zero_fst]
          · simp only [beq_false_of_ne hwb, Bool.false_eq_true, ↓reduceIte]
            by_cases hdab : quadDot a b = 0
            · simp only [hdab, beq_self_eq_true, ↓reduceIte, f4ZeroVec, mul_zero, zero_mul,
                waveCoeff_zero_fst]
            · simp only [beq_false_of_ne hdab, Bool.false_eq_true, ↓reduceIte,
                fastReflectCoeff_eq b hb a ha, fastTermsVec_eq]
              exact List.map_congr_left fun w _ ↦ by rw [waveCoeff_scale]; ring
      rw [ha_eq]; dsimp only [f4ZeroVec]
      rw [fastVecSum_map f4WaveList f4FullList (fun a w ↦ waveCoeff (innerTerms b a) w)]
      exact List.map_congr_left fun w _ ↦ (waveCoeff_flatMap _ _ w).symm
  dsimp only [f4FastWaveVec]; rw [List.map_congr_left hb_eq]; dsimp only [f4ZeroVec]
  rw [fastVecSum_map f4WaveList f4PosList
    (fun b w ↦ waveCoeff (f4FullList.flatMap (innerTerms b)) w)]
  exact List.map_congr_left fun w _ ↦ (waveCoeff_flatMap _ _ w).symm

private lemma forall_mem_eq_of_map_eq {α β : Type*} {L : List α} {f g : α → β}
    (h : L.map f = L.map g) : ∀ x ∈ L, f x = g x := by
  induction L with
  | nil => intro _ hx; cases hx
  | cons _ _ ih =>
    rcases List.cons.inj h with ⟨h1, h2⟩
    intro x hx; rcases List.mem_cons.mp hx with rfl | hm <;> [exact h1; exact ih h2 x hm]

private abbrev vecOk1 (i j : Fin 4) : Prop :=
  f4FastWaveVec f4WeightCase1 f4WeightCase1 i j = fastTermsVec 1 (f4RHSTermsCase1 i j)
private abbrev vecOk2 (i j : Fin 4) : Prop :=
  f4FastWaveVec f4WeightBarCase2 f4WeightCCase2 i j = fastTermsVec 1 (f4RHSTermsCase2 i j)

private lemma v1_a : vecOk1 0 0 ∧ vecOk1 0 1 := by decide
private lemma v1_b : vecOk1 0 2 ∧ vecOk1 0 3 := by decide
private lemma v1_c : vecOk1 1 1 ∧ vecOk1 1 2 := by decide
private lemma v1_d : vecOk1 1 3 ∧ vecOk1 2 2 := by decide
private lemma v1_e : vecOk1 2 3 ∧ vecOk1 3 3 := by decide

private lemma v2_a : vecOk2 0 0 ∧ vecOk2 0 1 := by decide
private lemma v2_b : vecOk2 0 2 ∧ vecOk2 0 3 := by decide
private lemma v2_c : vecOk2 1 1 ∧ vecOk2 1 2 := by decide
private lemma v2_d : vecOk2 1 3 ∧ vecOk2 2 2 := by decide
private lemma v2_e : vecOk2 2 3 ∧ vecOk2 3 3 := by decide

private lemma f4FastWaveCoeff_case1_le (i j : Fin 4) (hij : i ≤ j) :
    ∀ w ∈ f4WaveList,
      waveCoeff (f4LHSTerms f4WeightCase1 f4WeightCase1 i j) w =
        waveCoeff (f4RHSTermsCase1 i j) w := by
  refine forall_mem_eq_of_map_eq ?_
  have hrhs : f4WaveList.map (waveCoeff (f4RHSTermsCase1 i j)) =
      fastTermsVec 1 (f4RHSTermsCase1 i j) := by
    rw [fastTermsVec_eq]; exact List.map_congr_left fun _ _ ↦ (one_mul _).symm
  rw [← f4FastWaveVec_eq, hrhs]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact v1_a.1
  · exact v1_a.2
  · exact v1_b.1
  · exact v1_b.2
  · exact absurd hij (by decide)
  · exact v1_c.1
  · exact v1_c.2
  · exact v1_d.1
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact v1_d.2
  · exact v1_e.1
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact v1_e.2

private lemma f4FastWaveCoeff_case2_le (i j : Fin 4) (hij : i ≤ j) :
    ∀ w ∈ f4WaveList,
      waveCoeff (f4LHSTerms f4WeightBarCase2 f4WeightCCase2 i j) w =
        waveCoeff (f4RHSTermsCase2 i j) w := by
  refine forall_mem_eq_of_map_eq ?_
  have hrhs : f4WaveList.map (waveCoeff (f4RHSTermsCase2 i j)) =
      fastTermsVec 1 (f4RHSTermsCase2 i j) := by
    rw [fastTermsVec_eq]; exact List.map_congr_left fun _ _ ↦ (one_mul _).symm
  rw [← f4FastWaveVec_eq, hrhs]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact v2_a.1
  · exact v2_a.2
  · exact v2_b.1
  · exact v2_b.2
  · exact absurd hij (by decide)
  · exact v2_c.1
  · exact v2_c.2
  · exact v2_d.1
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact v2_d.2
  · exact v2_e.1
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact v2_e.2
private lemma f4LHSTerms_comm (wBar wC : IntQuad → ℤ) (i j : Fin 4) :
    f4LHSTerms wBar wC j i = f4LHSTerms wBar wC i j := by
  dsimp [f4LHSTerms]
  refine List.flatMap_congr fun b _ ↦
    List.flatMap_congr fun a _ ↦ List.map_congr_left fun p _ ↦ ?_
  exact Prod.ext (by ring) rfl

private lemma f4FullList_norm_partition_bool :
    f4FullList.all (fun t ↦
      (decide (t ∈ f4ShortFullList) && (quadDot t t == 4)) ||
      (decide (t ∈ f4LongFullList) && !(quadDot t t == 4))) = true := by
  decide

private lemma f4FullList_norm_partition {t : IntQuad} (ht : t ∈ f4FullList) :
    (t ∈ f4ShortFullList ∧ (quadDot t t == 4) = true) ∨
      (t ∈ f4LongFullList ∧ (quadDot t t == 4) = false) := by
  have hb := List.all_eq_true.mp f4FullList_norm_partition_bool t ht
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hb
  exact hb

private lemma f4WeightCase1_spec {t : IntQuad} (ht : t ∈ f4FullList) (q : ℂ) :
    f4Multiplicity q (-2 * q) (f4TupleVec t) = (f4WeightCase1 t : ℂ) * q := by
  rcases f4FullList_norm_partition ht with ⟨hs, hd⟩ | ⟨hl, hd⟩
  · rw [f4Multiplicity_short hs]; dsimp [f4WeightCase1]; rw [hd]; norm_num
  · rw [f4Multiplicity_long hl]; dsimp [f4WeightCase1]; rw [hd]; norm_num

private lemma f4WeightCCase2_spec {t : IntQuad} (ht : t ∈ f4FullList) (q : ℂ) :
    f4Multiplicity q (-4 * q) (f4TupleVec t) = (f4WeightCCase2 t : ℂ) * q := by
  rcases f4FullList_norm_partition ht with ⟨hs, hd⟩ | ⟨hl, hd⟩
  · rw [f4Multiplicity_short hs]; dsimp [f4WeightCCase2]; rw [hd]; norm_num
  · rw [f4Multiplicity_long hl]; dsimp [f4WeightCCase2]; rw [hd]; norm_num

private lemma f4WeightBarCase2_spec {t : IntQuad} (ht : t ∈ f4FullList) (q : ℂ) :
    f4Multiplicity 0 (-4 * q) (f4TupleVec t) = (f4WeightBarCase2 t : ℂ) * q := by
  rcases f4FullList_norm_partition ht with ⟨hs, hd⟩ | ⟨hl, hd⟩
  · rw [f4Multiplicity_short hs]; dsimp [f4WeightBarCase2]; rw [hd]; norm_num
  · rw [f4Multiplicity_long hl]; dsimp [f4WeightBarCase2]; rw [hd]; norm_num

/-- Reduction of the double sum over $F_4^+$ on basis pair `(stdBasisVec i, stdBasisVec j)` to
$\frac{q^2}{64}$ times the cosine expansion of `f4LHSTerms`. -/
private lemma f4Pos_basis_cot_sin_sum_eq_lhsTerms {qBar rBar q r q₀ : ℂ}
    {wBar wC : IntQuad → ℤ}
    (hwBar : ∀ t ∈ f4FullList, f4Multiplicity qBar rBar (f4TupleVec t) = (wBar t : ℂ) * q₀)
    (hwC : ∀ t ∈ f4FullList, f4Multiplicity q r (f4TupleVec t) = (wC t : ℂ) * q₀)
    {x : Fin 4 → ℂ} (hx : x ∈ TrigRegDomain (stdComplexBilin 4) f4PosConfig)
    (i j : Fin 4) :
    (∑ α ∈ f4PosConfig, ∑ β ∈ f4PosConfig,
      f4Multiplicity qBar rBar α * f4Multiplicity q r β *
        stdComplexBilin 4 α β * stdComplexBilin 4 β (stdBasisVec i) *
          stdComplexBilin 4 β (stdBasisVec j) *
        Complex.sin (2 * stdComplexBilin 4 α x) * Complex.cot (stdComplexBilin 4 β x)) =
      (q₀ ^ 2 / 64) *
        ((f4LHSTerms wBar wC i j).map fun p ↦ (p.1 : ℂ) * Complex.cos (quadEval p.2 x)).sum := by
  have hx_full : x ∈ TrigRegDomain (stdComplexBilin 4) f4Config :=
    trigRegDomain_f4Config_eq.symm ▸ hx
  have hfull_eq : (∑ α ∈ f4Config, ∑ β ∈ f4PosConfig,
      f4Multiplicity qBar rBar α * f4Multiplicity q r β *
        stdComplexBilin 4 α β * stdComplexBilin 4 β (stdBasisVec i) *
          stdComplexBilin 4 β (stdBasisVec j) *
        Complex.sin (2 * stdComplexBilin 4 α x) * Complex.cot (stdComplexBilin 4 β x)) =
      2 * ∑ α ∈ f4PosConfig, ∑ β ∈ f4PosConfig,
        f4Multiplicity qBar rBar α * f4Multiplicity q r β *
          stdComplexBilin 4 α β * stdComplexBilin 4 β (stdBasisVec i) *
            stdComplexBilin 4 β (stdBasisVec j) *
          Complex.sin (2 * stdComplexBilin 4 α x) * Complex.cot (stdComplexBilin 4 β x) := by
    rw [sum_f4Config_eq_sum_f4PosConfig, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rcases mem_f4PosConfig_iff.mp hα with ⟨ta, hta, rfl⟩
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [f4Multiplicity_neg _ _ (List.mem_append_left _ hta)]
    simp only [map_neg, LinearMap.neg_apply, mul_neg, Complex.sin_neg]; ring
  have hreflect_b : ∀ b ∈ f4FullList,
      (∑ α ∈ f4Config,
        f4Multiplicity qBar rBar α * f4Multiplicity q r (f4TupleVec b) *
          stdComplexBilin 4 α (f4TupleVec b) *
          stdComplexBilin 4 (f4TupleVec b) (stdBasisVec i) *
          stdComplexBilin 4 (f4TupleVec b) (stdBasisVec j) *
          Complex.sin (2 * stdComplexBilin 4 α x) *
          Complex.cot (stdComplexBilin 4 (f4TupleVec b) x)) =
      (q₀ ^ 2 / 32) *
        ((f4FullList.flatMap fun a ↦
          let scale : ℤ := wBar a * wC b * quadDot a b * quadCoord b i * quadCoord b j
          (f4ReflectCosTerms a b (f4ReflectCoeff b a)).map fun p ↦ (scale * p.1, p.2)).map
            fun p ↦ (p.1 : ℂ) * Complex.cos (quadEval p.2 x)).sum := by
    intro b hb
    have hsin_b : Complex.sin (stdComplexBilin 4 (f4TupleVec b) x) ≠ 0 :=
      mem_trigRegDomain.mp hx_full _ (mem_f4Config_iff.mpr ⟨b, hb, rfl⟩)
    let g : IntQuad → ℂ := fun a ↦
      f4Multiplicity qBar rBar (f4TupleVec a) * f4Multiplicity q r (f4TupleVec b) *
        stdComplexBilin 4 (f4TupleVec a) (f4TupleVec b) *
        stdComplexBilin 4 (f4TupleVec b) (stdBasisVec i) *
        stdComplexBilin 4 (f4TupleVec b) (stdBasisVec j) *
        Complex.sin (2 * stdComplexBilin 4 (f4TupleVec a) x) *
        Complex.cot (stdComplexBilin 4 (f4TupleVec b) x)
    have hbij_list : (f4FullList.map g).sum =
        (f4FullList.map fun a ↦ g (f4ReflectQuad b a)).sum := by
      classical
      rw [← List.sum_toFinset _ f4FullList_nodup]
      have hbij : ∑ a ∈ f4FullList.toFinset, g a =
          ∑ a ∈ f4FullList.toFinset, g (f4ReflectQuad b a) :=
        Finset.sum_bij (fun a _ ↦ f4ReflectQuad b a)
          (fun a ha ↦ List.mem_toFinset.mpr
            (f4ReflectQuad_props b hb a (List.mem_toFinset.mp ha)).1)
          (fun a₁ h₁ a₂ h₂ heq ↦ by
            have p₁ := f4ReflectQuad_props b hb a₁ (List.mem_toFinset.mp h₁)
            have p₂ := f4ReflectQuad_props b hb a₂ (List.mem_toFinset.mp h₂)
            rw [← p₁.2.1, heq, p₂.2.1])
          (fun a ha ↦ let p := f4ReflectQuad_props b hb a (List.mem_toFinset.mp ha)
            ⟨f4ReflectQuad b a, List.mem_toFinset.mpr p.1, p.2.1⟩)
          (fun a ha ↦ by rw [(f4ReflectQuad_props b hb a (List.mem_toFinset.mp ha)).2.1])
      rw [hbij, List.sum_toFinset _ f4FullList_nodup]
    have hg_avg : (f4FullList.map g).sum =
        (1 / 2 : ℂ) * (f4FullList.map fun a ↦ g a + g (f4ReflectQuad b a)).sum := by
      rw [List.sum_map_add, ← hbij_list]; ring
    rw [sum_f4Config]; change (f4FullList.map g).sum = _; rw [hg_avg]
    have hflat_map_sum : ∀ (L : List IntQuad) (F : IntQuad → List (ℤ × IntQuad)),
        ((L.flatMap F).map fun p ↦ (p.1 : ℂ) * Complex.cos (quadEval p.2 x)).sum =
          (L.map fun a ↦ ((F a).map fun p ↦ (p.1 : ℂ) * Complex.cos (quadEval p.2 x)).sum).sum := by
      intro L F; induction L with
      | nil => simp
      | cons hd tl ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    rw [hflat_map_sum, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
    congr 1; refine List.map_congr_left fun a ha ↦ ?_
    have hp := f4ReflectQuad_props b hb a ha
    have hwBar_ref : f4Multiplicity qBar rBar (f4TupleVec (f4ReflectQuad b a)) =
        (wBar a : ℂ) * q₀ := by
      rcases hp.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [f4Multiplicity_short h2, ← f4Multiplicity_short (q := qBar) (r := rBar) h1, hwBar a ha]
      · rw [f4Multiplicity_long h2, ← f4Multiplicity_long (q := qBar) (r := rBar) h1, hwBar a ha]
    have hdot_ref : stdComplexBilin 4 (f4TupleVec (f4ReflectQuad b a)) (f4TupleVec b) =
        -stdComplexBilin 4 (f4TupleVec a) (f4TupleVec b) := by
      rw [(stdComplexBilin_isSymm 4).eq _ (f4TupleVec b),
        (stdComplexBilin_isSymm 4).eq _ (f4TupleVec b),
        stdComplexBilin_f4TupleVec, stdComplexBilin_f4TupleVec, hp.2.2.1]
      push_cast; ring
    dsimp only [g]
    rw [hwBar a ha, hwBar_ref, hwC b hb, hdot_ref,
      (stdComplexBilin_isSymm 4).eq (f4TupleVec a) (f4TupleVec b),
      stdComplexBilin_f4TupleVec b a,
      stdComplexBilin_f4TupleVec_stdBasis b i, stdComplexBilin_f4TupleVec_stdBasis b j,
      two_mul_stdComplexBilin_f4TupleVec a x,
      two_mul_stdComplexBilin_f4TupleVec (f4ReflectQuad b a) x]
    have hcomb : (1 / 2 : ℂ) *
        ((wBar a : ℂ) * q₀ * ((wC b : ℂ) * q₀) * ((quadDot b a : ℂ) / 4) *
            ((quadCoord b i : ℂ) / 2) * ((quadCoord b j : ℂ) / 2) *
            Complex.sin (quadEval a x) * Complex.cot (stdComplexBilin 4 (f4TupleVec b) x) +
          (wBar a : ℂ) * q₀ * ((wC b : ℂ) * q₀) * -((quadDot b a : ℂ) / 4) *
            ((quadCoord b i : ℂ) / 2) * ((quadCoord b j : ℂ) / 2) *
            Complex.sin (quadEval (f4ReflectQuad b a) x) *
            Complex.cot (stdComplexBilin 4 (f4TupleVec b) x)) =
        (q₀ ^ 2 / 32) *
          (((wBar a * wC b * quadDot b a * quadCoord b i * quadCoord b j : ℤ) : ℂ) *
            ((Complex.sin (quadEval a x) - Complex.sin (quadEval (f4ReflectQuad b a) x)) *
              Complex.cot (stdComplexBilin 4 (f4TupleVec b) x))) := by
      push_cast; ring
    have hdot_comm : quadDot b a = quadDot a b := by dsimp [quadDot_def]; ring
    rw [hcomb, hdot_comm, sin_diff_mul_cot_eq_f4ReflectCosTerms ha hb hsin_b,
      ← List.sum_map_mul_left, List.map_map]
    congr 2
    exact List.map_congr_left fun p _ ↦ by dsimp; push_cast; ring
  have hswap_full : (∑ α ∈ f4Config, ∑ β ∈ f4PosConfig,
      f4Multiplicity qBar rBar α * f4Multiplicity q r β *
        stdComplexBilin 4 α β * stdComplexBilin 4 β (stdBasisVec i) *
          stdComplexBilin 4 β (stdBasisVec j) *
        Complex.sin (2 * stdComplexBilin 4 α x) * Complex.cot (stdComplexBilin 4 β x)) =
      (q₀ ^ 2 / 32) *
        ((f4LHSTerms wBar wC i j).map fun p ↦ (p.1 : ℂ) * Complex.cos (quadEval p.2 x)).sum := by
    rw [Finset.sum_comm, sum_f4PosConfig]
    have hflat_outer : ∀ (L : List IntQuad) (F : IntQuad → List (ℤ × IntQuad)),
        ((L.flatMap F).map fun p ↦ (p.1 : ℂ) * Complex.cos (quadEval p.2 x)).sum =
          (L.map fun b ↦ ((F b).map fun p ↦ (p.1 : ℂ) * Complex.cos (quadEval p.2 x)).sum).sum := by
      intro L F; induction L with
      | nil => simp
      | cons hd tl ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    dsimp only [f4LHSTerms]; rw [hflat_outer, ← List.sum_map_mul_left]; congr 1
    exact List.map_congr_left fun b hb ↦ hreflect_b b (List.mem_append_left _ hb)
  linear_combination (1 / 2 : ℂ) * (hswap_full.symm.trans hfull_eq).symm

private lemma f4RHSTermsCase1_eval (q : ℂ) (x : Fin 4 → ℂ) (i j : Fin 4) :
    (q ^ 2 / 64) *
        ((f4RHSTermsCase1 i j).map fun p ↦ (p.1 : ℂ) * Complex.cos (quadEval p.2 x)).sum =
      (-4 * q * universalDenominator 0 (f4Multiplicity q (-2 * q)) f4PosConfig x) *
        stdComplexBilin 4 (stdBasisVec i) (stdBasisVec j) := by
  have hij : stdComplexBilin 4 (stdBasisVec i) (stdBasisVec j) = if i = j then 1 else 0 := by
    simp [stdComplexBilin_apply, stdBasisVec_apply, eq_comm]
  rw [hij]; dsimp [f4RHSTermsCase1]
  by_cases h : i = j
  · subst h
    simp only [beq_self_eq_true, ↓reduceIte, universalDenominator_apply, zero_add,
      sum_f4PosConfig, mul_one]
    have hflat : ∀ L : List IntQuad,
        ((L.flatMap fun a ↦ [(-128 * f4WeightCase1 a, (0, 0, 0, 0)),
          (128 * f4WeightCase1 a, a)]).map
            fun p ↦ (p.1 : ℂ) * Complex.cos (quadEval p.2 x)).sum =
          (L.map fun a ↦ (-128 * (f4WeightCase1 a : ℂ)) * 1 +
            (128 * (f4WeightCase1 a : ℂ)) * Complex.cos (quadEval a x)).sum := by
      intro L; induction L with
      | nil => simp
      | cons hd tl ih =>
        have hq0 : quadEval (0, 0, 0, 0) x = 0 := by dsimp [quadEval]; ring
        simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.map_append,
          List.sum_cons, List.sum_nil, List.sum_append, ih, hq0, Complex.cos_zero]
        push_cast; ring
    rw [hflat, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
    congr 1; refine List.map_congr_left fun a ha ↦ ?_
    rw [f4WeightCase1_spec (List.mem_append_left _ ha) q]
    have hsin2 : Complex.sin (stdComplexBilin 4 (f4TupleVec a) x) ^ 2 =
        (1 - Complex.cos (quadEval a x)) / 2 := by
      have h2 := two_mul_sin_sq_eq_one_sub_cos_two_mul (stdComplexBilin 4 (f4TupleVec a) x)
      rw [two_mul_stdComplexBilin_f4TupleVec] at h2; linear_combination (1 / 2 : ℂ) * h2
    rw [hsin2]; ring
  · have hbf : (i == j) = false := beq_false_of_ne h
    simp [h, hbf]

private lemma f4RHSTermsCase2_eval (q : ℂ) (x : Fin 4 → ℂ) (i j : Fin 4) :
    (q ^ 2 / 64) *
        ((f4RHSTermsCase2 i j).map fun p ↦ (p.1 : ℂ) * Complex.cos (quadEval p.2 x)).sum =
      (4 * q * universalDenominator (36 * q) (f4Multiplicity 0 (-4 * q)) f4PosConfig x) *
        stdComplexBilin 4 (stdBasisVec i) (stdBasisVec j) := by
  have hij : stdComplexBilin 4 (stdBasisVec i) (stdBasisVec j) = if i = j then 1 else 0 := by
    simp [stdComplexBilin_apply, stdBasisVec_apply, eq_comm]
  rw [hij]; dsimp [f4RHSTermsCase2]
  by_cases h : i = j
  · subst h
    have hq0 : quadEval (0, 0, 0, 0) x = 0 := by dsimp [quadEval]; ring
    simp only [beq_self_eq_true, ↓reduceIte, universalDenominator_apply, sum_f4PosConfig,
      List.map_cons, List.sum_cons, hq0, Complex.cos_zero, mul_one, Int.cast_ofNat]
    have hflat : ∀ L : List IntQuad,
        ((L.flatMap fun a ↦ [(128 * f4WeightBarCase2 a, (0, 0, 0, 0)),
          (-128 * f4WeightBarCase2 a, a)]).map
            fun p ↦ (p.1 : ℂ) * Complex.cos (quadEval p.2 x)).sum =
          (L.map fun a ↦ (128 * (f4WeightBarCase2 a : ℂ)) * 1 +
            (-128 * (f4WeightBarCase2 a : ℂ)) * Complex.cos (quadEval a x)).sum := by
      intro L; induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.map_append,
          List.sum_cons, List.sum_nil, List.sum_append, ih, hq0, Complex.cos_zero]
        push_cast; ring
    rw [hflat, mul_add, ← List.sum_map_mul_left, mul_add, ← List.sum_map_mul_left]
    have h9216 : q ^ 2 / 64 * (9216 : ℂ) = 4 * q * (36 * q) := by ring
    rw [h9216]; congr 1
    refine congrArg List.sum (List.map_congr_left fun a ha ↦ ?_)
    rw [f4WeightBarCase2_spec (List.mem_append_left _ ha) q]
    have hsin2 : Complex.sin (stdComplexBilin 4 (f4TupleVec a) x) ^ 2 =
        (1 - Complex.cos (quadEval a x)) / 2 := by
      have h2 := two_mul_sin_sq_eq_one_sub_cos_two_mul (stdComplexBilin 4 (f4TupleVec a) x)
      rw [two_mul_stdComplexBilin_f4TupleVec] at h2
      linear_combination (1 / 2 : ℂ) * h2
    rw [hsin2]; ring
  · have hbf : (i == j) = false := beq_false_of_ne h
    simp [h, hbf]

private lemma bilinear_cot_sin_sum_of_basis (cBar c : (Fin 4 → ℂ) → ℂ) (K : ℂ) (x : Fin 4 → ℂ)
    (hbasis : ∀ i j : Fin 4,
      (∑ α ∈ f4PosConfig, ∑ β ∈ f4PosConfig,
        cBar α * c β * stdComplexBilin 4 α β * stdComplexBilin 4 β (stdBasisVec i) *
          stdComplexBilin 4 β (stdBasisVec j) *
          Complex.sin (2 * stdComplexBilin 4 α x) * Complex.cot (stdComplexBilin 4 β x)) =
        K * stdComplexBilin 4 (stdBasisVec i) (stdBasisVec j))
    (u v : Fin 4 → ℂ) :
    (∑ α ∈ f4PosConfig, ∑ β ∈ f4PosConfig,
      cBar α * c β * stdComplexBilin 4 α β * stdComplexBilin 4 β u * stdComplexBilin 4 β v *
        Complex.sin (2 * stdComplexBilin 4 α x) * Complex.cot (stdComplexBilin 4 β x)) =
      K * stdComplexBilin 4 u v := by
  have hu : u = ∑ i : Fin 4, u i • stdBasisVec i := by ext m; simp [stdBasisVec_apply]
  have hv : v = ∑ j : Fin 4, v j • stdBasisVec j := by ext m; simp [stdBasisVec_apply]
  let term : (Fin 4 → ℂ) → (Fin 4 → ℂ) → Fin 4 → Fin 4 → ℂ := fun α β i j ↦
    cBar α * c β * stdComplexBilin 4 α β * stdComplexBilin 4 β (stdBasisVec i) *
      stdComplexBilin 4 β (stdBasisVec j) *
      Complex.sin (2 * stdComplexBilin 4 α x) * Complex.cot (stdComplexBilin 4 β x)
  have hexp : ∀ α β : Fin 4 → ℂ,
      cBar α * c β * stdComplexBilin 4 α β * stdComplexBilin 4 β u * stdComplexBilin 4 β v *
        Complex.sin (2 * stdComplexBilin 4 α x) * Complex.cot (stdComplexBilin 4 β x) =
      ∑ i : Fin 4, ∑ j : Fin 4, u i * v j * term α β i j := by
    intro α β
    have hbu : stdComplexBilin 4 β u = ∑ i : Fin 4, u i * stdComplexBilin 4 β (stdBasisVec i) := by
      conv_lhs => rw [hu]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    have hbv : stdComplexBilin 4 β v = ∑ j : Fin 4, v j * stdComplexBilin 4 β (stdBasisVec j) := by
      conv_lhs => rw [hv]
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hbu, hbv]
    have hprod : cBar α * c β * stdComplexBilin 4 α β *
        (∑ i : Fin 4, u i * stdComplexBilin 4 β (stdBasisVec i)) *
        (∑ j : Fin 4, v j * stdComplexBilin 4 β (stdBasisVec j)) *
        Complex.sin (2 * stdComplexBilin 4 α x) * Complex.cot (stdComplexBilin 4 β x) =
        (∑ i : Fin 4, u i * stdComplexBilin 4 β (stdBasisVec i)) *
          ((∑ j : Fin 4, v j * stdComplexBilin 4 β (stdBasisVec j)) *
            (cBar α * c β * stdComplexBilin 4 α β *
              Complex.sin (2 * stdComplexBilin 4 α x) * Complex.cot (stdComplexBilin 4 β x))) := by
      ring
    rw [hprod, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [term]; ring
  simp_rw [hexp]
  have hswap_outer : (∑ α ∈ f4PosConfig, ∑ β ∈ f4PosConfig, ∑ i : Fin 4, ∑ j : Fin 4,
      u i * v j * term α β i j) =
      ∑ i : Fin 4, ∑ j : Fin 4, u i * v j *
        (∑ α ∈ f4PosConfig, ∑ β ∈ f4PosConfig, term α β i j) := by
    have h1 : ∀ α ∈ f4PosConfig,
        (∑ β ∈ f4PosConfig, ∑ i : Fin 4, ∑ j : Fin 4, u i * v j * term α β i j) =
        ∑ i : Fin 4, ∑ j : Fin 4, u i * v j * ∑ β ∈ f4PosConfig, term α β i j := fun _ _ ↦ by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap_outer]
  simp_rw [show ∀ i j, (∑ α ∈ f4PosConfig, ∑ β ∈ f4PosConfig, term α β i j) =
    K * stdComplexBilin 4 (stdBasisVec i) (stdBasisVec j) from hbasis]
  have hij : ∀ i j : Fin 4,
      stdComplexBilin 4 (stdBasisVec i) (stdBasisVec j) = if i = j then 1 else 0 := by
    intro i j; simp [stdComplexBilin_apply, stdBasisVec_apply, eq_comm]
  simp only [hij, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    stdComplexBilin_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Identity `\eqref{new identity for e}` for $F_4^+$ in Case 1 (`r = -2q`)** (`main.tex:2651,
2685`). -/
theorem f4Pos_universal_identity_sum_case1 (q : ℂ) {x : Fin 4 → ℂ}
    (hx : x ∈ TrigRegDomain (stdComplexBilin 4) f4PosConfig) (u v : Fin 4 → ℂ) :
    (∑ α ∈ f4PosConfig, ∑ β ∈ f4PosConfig,
      f4Multiplicity q (-2 * q) α * f4Multiplicity q (-2 * q) β *
        stdComplexBilin 4 α β * stdComplexBilin 4 β u * stdComplexBilin 4 β v *
        Complex.sin (2 * stdComplexBilin 4 α x) * Complex.cot (stdComplexBilin 4 β x)) =
      (-4 * q * universalDenominator 0 (f4Multiplicity q (-2 * q)) f4PosConfig x) *
        stdComplexBilin 4 u v := by
  refine bilinear_cot_sin_sum_of_basis _ _ _ x (fun i j ↦ ?_) u v
  rw [f4Pos_basis_cot_sin_sum_eq_lhsTerms (fun t ht ↦ f4WeightCase1_spec ht q)
      (fun t ht ↦ f4WeightCase1_spec ht q) hx i j, ← f4RHSTermsCase1_eval q x i j]
  congr 1
  have hrhs_mem := f4RHSTerms_mem_waveList
  rw [sum_cos_quadEval_eq_waveList f4WaveList_nodup _ (f4LHSTerms_mem_waveList _ _ i j),
    sum_cos_quadEval_eq_waveList f4WaveList_nodup _ (hrhs_mem.1 i j)]
  refine congrArg List.sum (List.map_congr_left fun w hw ↦ ?_)
  rcases le_total i j with hij | hji
  · rw [f4FastWaveCoeff_case1_le i j hij w hw]
  · have hrhs_sym : f4RHSTermsCase1 i j = f4RHSTermsCase1 j i := by
      fin_cases i <;> fin_cases j <;> rfl
    rw [f4LHSTerms_comm _ _ j i, hrhs_sym, f4FastWaveCoeff_case1_le j i hji w hw]

/-- **Identity `\eqref{new identity for e}` for $F_4^+$ in Case 2 (`r = -4q`)** (`main.tex:2655,
2685`). -/
theorem f4Pos_universal_identity_sum_case2 (q : ℂ) {x : Fin 4 → ℂ}
    (hx : x ∈ TrigRegDomain (stdComplexBilin 4) f4PosConfig) (u v : Fin 4 → ℂ) :
    (∑ α ∈ f4PosConfig, ∑ β ∈ f4PosConfig,
      f4Multiplicity 0 (-4 * q) α * f4Multiplicity q (-4 * q) β *
        stdComplexBilin 4 α β * stdComplexBilin 4 β u * stdComplexBilin 4 β v *
        Complex.sin (2 * stdComplexBilin 4 α x) * Complex.cot (stdComplexBilin 4 β x)) =
      (4 * q * universalDenominator (36 * q) (f4Multiplicity 0 (-4 * q)) f4PosConfig x) *
        stdComplexBilin 4 u v := by
  refine bilinear_cot_sin_sum_of_basis _ _ _ x (fun i j ↦ ?_) u v
  rw [f4Pos_basis_cot_sin_sum_eq_lhsTerms (fun t ht ↦ f4WeightBarCase2_spec ht q)
      (fun t ht ↦ f4WeightCCase2_spec ht q) hx i j, ← f4RHSTermsCase2_eval q x i j]
  congr 1
  have hrhs_mem := f4RHSTerms_mem_waveList
  rw [sum_cos_quadEval_eq_waveList f4WaveList_nodup _ (f4LHSTerms_mem_waveList _ _ i j),
    sum_cos_quadEval_eq_waveList f4WaveList_nodup _ (hrhs_mem.2 i j)]
  refine congrArg List.sum (List.map_congr_left fun w hw ↦ ?_)
  rcases le_total i j with hij | hji
  · rw [f4FastWaveCoeff_case2_le i j hij w hw]
  · have hrhs_sym : f4RHSTermsCase2 i j = f4RHSTermsCase2 j i := by
      fin_cases i <;> fin_cases j <;> rfl
    rw [f4LHSTerms_comm _ _ j i, hrhs_sym, f4FastWaveCoeff_case2_le j i hji w hw]

end F4CosineFourier

/-! ### Proposition 8.3 (`\label{e for F4.new formula}`) and Theorem 8.4 -/

section Proposition83AndTheorem84

/-- Numerator vector $B^k(x) = \sin x^k (\cos x^k (-1 + \sum_{i \neq k} \cos 2x^i) - 2 \prod_{i
\neq k} \cos x^i)$ in Proposition 8.3 Case 1 (`r = -2q`, `main.tex:2583`). -/
def f4IdentityVecCase1 (x : Fin 4 → ℂ) (k : Fin 4) : ℂ :=
  Complex.sin (x k) *
    (Complex.cos (x k) * (-1 + ∑ i ∈ Finset.univ.erase k, Complex.cos (2 * x i)) -
      2 * ∏ i ∈ Finset.univ.erase k, Complex.cos (x i))

/-- Denominator $h(x) = 6q + \frac{1}{2} \sum_{\alpha \in F_4^+} c_\alpha \cos(2(\alpha, x))$ in
Proposition 8.3 Case 1 (`r = -2q`, `main.tex:2585`). -/
def f4IdentityDenomCase1 (q : ℂ) (x : Fin 4 → ℂ) : ℂ :=
  6 * q + (1 / 2 : ℂ) *
    ∑ α ∈ f4PosConfig, f4Multiplicity q (-2 * q) α * Complex.cos (2 * stdComplexBilin 4 α x)

/-- Numerator vector $B^k(x) = \sin x^k (\cos x^k + 2 \prod_{i \neq k} \cos x^i)$ in
Proposition 8.3 Case 2 (`r = -4q`, `main.tex:2593`). -/
def f4IdentityVecCase2 (x : Fin 4 → ℂ) (k : Fin 4) : ℂ :=
  Complex.sin (x k) * (Complex.cos (x k) + 2 * ∏ i ∈ Finset.univ.erase k, Complex.cos (x i))

/-- Denominator $h(x) = -q (6 + \sum_{i=1}^4 \cos 2x^i + 8 \prod_{i=1}^4 \cos x^i)$ in
Proposition 8.3 Case 2 (`r = -4q`, `main.tex:2595`). -/
def f4IdentityDenomCase2 (q : ℂ) (x : Fin 4 → ℂ) : ℂ :=
  -q * (6 + (∑ i : Fin 4, Complex.cos (2 * x i)) + 8 * ∏ i : Fin 4, Complex.cos (x i))

/-- Exact equality $h^{(1)}(x) = -H^{(1)}(x)$ between Proposition 8.3 and Theorem 8.5 Case (1). -/
theorem f4IdentityDenomCase1_eq_neg_universalDenominator (q : ℂ) (x : Fin 4 → ℂ) :
    f4IdentityDenomCase1 q x =
      -universalDenominator 0 (f4Multiplicity q (-2 * q)) f4PosConfig x := by
  rw [universalDenominator_apply]; dsimp [f4IdentityDenomCase1]
  rw [sum_f4PosConfig, sum_f4PosConfig]
  dsimp only [f4PosList_def]
  have hs : ∀ t ∈ f4ShortPosList, f4Multiplicity q (-2 * q) (f4TupleVec t) = -2 * q :=
    fun t ht ↦ f4Multiplicity_short (List.mem_append_left _ ht)
  have hl : ∀ t ∈ f4LongPosList, f4Multiplicity q (-2 * q) (f4TupleVec t) = q :=
    fun t ht ↦ f4Multiplicity_long (List.mem_append_left _ ht)
  have hsin2 : ∀ z : ℂ, Complex.sin z ^ 2 = (1 - Complex.cos (2 * z)) / 2 := fun z ↦ by
    linear_combination (1 / 2 : ℂ) * two_mul_sin_sq_eq_one_sub_cos_two_mul z
  simp_rw [hsin2]
  simp only [List.map_append, List.sum_append]
  have hs1 : (f4ShortPosList.map fun t ↦
      f4Multiplicity q (-2 * q) (f4TupleVec t) *
        Complex.cos (2 * stdComplexBilin 4 (f4TupleVec t) x)).sum =
      (-2 * q) * (f4ShortPosList.map fun t ↦
        Complex.cos (2 * stdComplexBilin 4 (f4TupleVec t) x)).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun t ht ↦ by rw [hs t ht])
  have hl1 : (f4LongPosList.map fun t ↦
      f4Multiplicity q (-2 * q) (f4TupleVec t) *
        Complex.cos (2 * stdComplexBilin 4 (f4TupleVec t) x)).sum =
      q * (f4LongPosList.map fun t ↦
        Complex.cos (2 * stdComplexBilin 4 (f4TupleVec t) x)).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun t ht ↦ by rw [hl t ht])
  have hconst_s : ∀ c : ℂ, (f4ShortPosList.map fun _ ↦ c).sum = 12 * c := fun c ↦ by
    simp only [f4ShortPosList_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  have hconst_l : ∀ c : ℂ, (f4LongPosList.map fun _ ↦ c).sum = 12 * c := fun c ↦ by
    simp only [f4LongPosList_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  have hs2 : (f4ShortPosList.map fun t ↦
      f4Multiplicity q (-2 * q) (f4TupleVec t) *
        ((1 - Complex.cos (2 * stdComplexBilin 4 (f4TupleVec t) x)) / 2)).sum =
      (-q) * (12 : ℂ) + q * (f4ShortPosList.map fun t ↦
        Complex.cos (2 * stdComplexBilin 4 (f4TupleVec t) x)).sum := by
    have heq : (f4ShortPosList.map fun t ↦
        f4Multiplicity q (-2 * q) (f4TupleVec t) *
          ((1 - Complex.cos (2 * stdComplexBilin 4 (f4TupleVec t) x)) / 2)) =
        f4ShortPosList.map fun t ↦
          (-q) + q * Complex.cos (2 * stdComplexBilin 4 (f4TupleVec t) x) :=
      List.map_congr_left fun t ht ↦ by rw [hs t ht]; ring
    rw [heq, List.sum_map_add, List.sum_map_mul_left, hconst_s]; ring
  have hl2 : (f4LongPosList.map fun t ↦
      f4Multiplicity q (-2 * q) (f4TupleVec t) *
        ((1 - Complex.cos (2 * stdComplexBilin 4 (f4TupleVec t) x)) / 2)).sum =
      (q / 2) * (12 : ℂ) - (q / 2) * (f4LongPosList.map fun t ↦
        Complex.cos (2 * stdComplexBilin 4 (f4TupleVec t) x)).sum := by
    have heq : (f4LongPosList.map fun t ↦
        f4Multiplicity q (-2 * q) (f4TupleVec t) *
          ((1 - Complex.cos (2 * stdComplexBilin 4 (f4TupleVec t) x)) / 2)) =
        f4LongPosList.map fun t ↦
          (q / 2) + (-q / 2) * Complex.cos (2 * stdComplexBilin 4 (f4TupleVec t) x) :=
      List.map_congr_left fun t ht ↦ by rw [hl t ht]; ring
    rw [heq, List.sum_map_add, List.sum_map_mul_left, hconst_l]; ring
  rw [hs1, hl1, hs2, hl2]; ring

/-- Exact equality $h^{(2)}(x) = -\frac{1}{2} H^{(2)}(x)$ between Proposition 8.3 and Theorem 8.5
Case (2). -/
theorem f4IdentityDenomCase2_eq_neg_half_universalDenominator (q : ℂ) (x : Fin 4 → ℂ) :
    f4IdentityDenomCase2 q x =
      -(1 / 2 : ℂ) * universalDenominator (36 * q) (f4Multiplicity 0 (-4 * q)) f4PosConfig x := by
  rw [universalDenominator_apply]; dsimp [f4IdentityDenomCase2]
  rw [sum_f4PosConfig]
  have hsin2 : ∀ z : ℂ, Complex.sin z ^ 2 = (1 - Complex.cos (2 * z)) / 2 := fun z ↦ by
    linear_combination (1 / 2 : ℂ) * two_mul_sin_sq_eq_one_sub_cos_two_mul z
  simp_rw [hsin2]
  dsimp only [f4PosList_def]; rw [List.map_append, List.sum_append]
  have hl0 : (f4LongPosList.map fun t ↦
      f4Multiplicity 0 (-4 * q) (f4TupleVec t) *
        ((1 - Complex.cos (2 * stdComplexBilin 4 (f4TupleVec t) x)) / 2)).sum = 0 := by
    have hz : (f4LongPosList.map fun t ↦
        f4Multiplicity 0 (-4 * q) (f4TupleVec t) *
          ((1 - Complex.cos (2 * stdComplexBilin 4 (f4TupleVec t) x)) / 2)) =
        f4LongPosList.map fun _ ↦ (0 : ℂ) :=
      List.map_congr_left fun t ht ↦ by
        rw [f4Multiplicity_long (List.mem_append_left _ ht), zero_mul]
    rw [hz]; simp
  have hconst_s : ∀ c : ℂ, (f4ShortPosList.map fun _ ↦ c).sum = 12 * c := fun c ↦ by
    simp only [f4ShortPosList_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  have hs_val : (f4ShortPosList.map fun t ↦
      f4Multiplicity 0 (-4 * q) (f4TupleVec t) *
        ((1 - Complex.cos (2 * stdComplexBilin 4 (f4TupleVec t) x)) / 2)).sum =
      (-2 * q) * (12 - (f4ShortPosList.map fun t ↦ Complex.cos (quadEval t x)).sum) := by
    have heq : (f4ShortPosList.map fun t ↦
        f4Multiplicity 0 (-4 * q) (f4TupleVec t) *
          ((1 - Complex.cos (2 * stdComplexBilin 4 (f4TupleVec t) x)) / 2)) =
        f4ShortPosList.map fun t ↦ (-2 * q) + (2 * q) * Complex.cos (quadEval t x) :=
      List.map_congr_left fun t ht ↦ by
        rw [f4Multiplicity_short (List.mem_append_left _ ht),
          two_mul_stdComplexBilin_f4TupleVec]; ring
    rw [heq, List.sum_map_add, hconst_s]
    have hrhs : (-2 * q) * (12 - (f4ShortPosList.map fun t ↦ Complex.cos (quadEval t x)).sum) =
        12 * (-2 * q) + (2 * q) * (f4ShortPosList.map fun t ↦ Complex.cos (quadEval t x)).sum := by
      ring
    rw [hrhs, ← List.sum_map_mul_left]
  rw [hl0, add_zero, hs_val]
  have hcos_short : (f4ShortPosList.map fun t ↦ Complex.cos (quadEval t x)).sum =
      (∑ i : Fin 4, Complex.cos (2 * x i)) + 8 * ∏ i : Fin 4, Complex.cos (x i) := by
    rw [Fin.sum_univ_four, Fin.prod_univ_four]
    dsimp [f4ShortPosList_def, quadEval]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
      one_mul, neg_one_mul, zero_mul, add_zero, zero_add]
    have h8 : Complex.cos (x 0 + x 1 + x 2 + x 3) + Complex.cos (x 0 + x 1 + x 2 + -x 3) +
        (Complex.cos (x 0 + x 1 + -x 2 + x 3) + Complex.cos (x 0 + x 1 + -x 2 + -x 3)) +
        ((Complex.cos (x 0 + -x 1 + x 2 + x 3) + Complex.cos (x 0 + -x 1 + x 2 + -x 3)) +
          (Complex.cos (x 0 + -x 1 + -x 2 + x 3) + Complex.cos (x 0 + -x 1 + -x 2 + -x 3))) =
        8 * (Complex.cos (x 0) * Complex.cos (x 1) * Complex.cos (x 2) * Complex.cos (x 3)) := by
      simp only [← sub_eq_add_neg, Complex.cos_add, Complex.cos_sub]
      ring
    linear_combination h8
  rw [hcos_short]; ring

private lemma list_sum_apply_fin4 (L : List IntQuad) (g : IntQuad → Fin 4 → ℂ) (k : Fin 4) :
    (L.map fun t ↦ g t k).sum = (L.map g).sum k := by
  induction L with
  | nil => rfl
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]

private lemma list_sum_smul_f4TupleVec_apply (L : List IntQuad) (w : IntQuad → ℂ)
    (x : Fin 4 → ℂ) (k : Fin 4) :
    ((L.map fun t ↦ (w t *
      Complex.sin (2 * stdComplexBilin 4 (f4TupleVec t) x)) • f4TupleVec t).sum) k =
    (L.map fun t ↦ w t * Complex.sin (quadEval t x) * f4TupleVec t k).sum := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, ih, two_mul_stdComplexBilin_f4TupleVec, mul_assoc]

private lemma fin4_univ_erases :
    (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} ∧
    (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} ∧
    (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} ∧
    (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide

private lemma f4ShortPosList_sin_quadEval_sum (x : Fin 4 → ℂ) (k : Fin 4) :
    (f4ShortPosList.map fun t ↦ Complex.sin (quadEval t x) * f4TupleVec t k).sum =
      2 * Complex.sin (x k) * Complex.cos (x k) +
        4 * Complex.sin (x k) * ∏ i ∈ Finset.univ.erase k, Complex.cos (x i) := by
  rcases fin4_univ_erases with ⟨he0, he1, he2, he3⟩
  fin_cases k <;> (
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, he0, he1, he2, he3]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    dsimp only [f4ShortPosList_def]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    dsimp [f4TupleVec_def, quadEval]; push_cast
    simp only [one_mul, neg_one_mul, zero_mul, add_zero, zero_add,
      ← sub_eq_add_neg, Complex.sin_two_mul]
    simp only [Complex.sin_add, Complex.sin_sub, Complex.cos_add, Complex.cos_sub]; ring)

/-- Component identity `h⁻¹ B^k = e^k` between Proposition 8.3 and Theorem 8.5 in Case 1
(`main.tex:2629`). -/
theorem f4IdentityField_eq_universalIdentityField_case1 {q : ℂ} (hq : q ≠ 0) (x : Fin 4 → ℂ) :
    (fun k ↦ (f4IdentityDenomCase1 q x)⁻¹ * f4IdentityVecCase1 x k) =
      universalIdentityField (-1 / (4 * q)) 0 (f4Multiplicity q (-2 * q)) f4PosConfig x := by
  rw [universalIdentityField_apply, f4IdentityDenomCase1_eq_neg_universalDenominator]
  ext k; rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, sum_f4PosConfig]
  have hs : ∀ t ∈ f4ShortPosList, f4Multiplicity q (-2 * q) (f4TupleVec t) = -2 * q :=
    fun t ht ↦ f4Multiplicity_short (List.mem_append_left _ ht)
  have hl : ∀ t ∈ f4LongPosList, f4Multiplicity q (-2 * q) (f4TupleVec t) = q :=
    fun t ht ↦ f4Multiplicity_long (List.mem_append_left _ ht)
  suffices hnum : ((f4PosList.map fun t ↦
      (f4Multiplicity q (-2 * q) (f4TupleVec t) *
        Complex.sin (2 * stdComplexBilin 4 (f4TupleVec t) x)) • f4TupleVec t).sum) k =
      4 * q * f4IdentityVecCase1 x k by
    change _ = _ * (f4PosList.map fun t ↦
      ((f4Multiplicity q (-2 * q) (f4TupleVec t) *
        Complex.sin (2 * stdComplexBilin 4 (f4TupleVec t) x)) • f4TupleVec t) k).sum
    rw [list_sum_apply_fin4, hnum, inv_neg]; field_simp [hq]
  dsimp only [f4PosList_def]; rw [List.map_append, List.sum_append, Pi.add_apply]
  have hs_k : ((f4ShortPosList.map fun t ↦
      (f4Multiplicity q (-2 * q) (f4TupleVec t) *
        Complex.sin (2 * stdComplexBilin 4 (f4TupleVec t) x)) • f4TupleVec t).sum) k =
      (-2 * q) * (f4ShortPosList.map fun t ↦
        Complex.sin (quadEval t x) * (f4TupleVec t k)).sum := by
    rw [list_sum_smul_f4TupleVec_apply, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun t ht ↦ by rw [hs t ht, mul_assoc])
  have hl_k : ((f4LongPosList.map fun t ↦
      (f4Multiplicity q (-2 * q) (f4TupleVec t) *
        Complex.sin (2 * stdComplexBilin 4 (f4TupleVec t) x)) • f4TupleVec t).sum) k =
      q * (f4LongPosList.map fun t ↦
        Complex.sin (quadEval t x) * (f4TupleVec t k)).sum := by
    rw [list_sum_smul_f4TupleVec_apply, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun t ht ↦ by rw [hl t ht, mul_assoc])
  rw [hs_k, hl_k, f4ShortPosList_sin_quadEval_sum]
  rcases fin4_univ_erases with ⟨he0, he1, he2, he3⟩
  have hl_trig : (f4LongPosList.map fun t ↦ Complex.sin (quadEval t x) * f4TupleVec t k).sum =
      4 * Complex.sin (x k) * Complex.cos (x k) *
        ∑ i ∈ Finset.univ.erase k, Complex.cos (2 * x i) := by
    fin_cases k <;> (
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, he0, he1, he2, he3]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      dsimp only [f4LongPosList_def]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      dsimp [f4TupleVec_def, quadEval]; push_cast
      simp only [neg_mul, zero_mul, add_zero, zero_add, ← sub_eq_add_neg]
      simp only [Complex.sin_add, Complex.sin_sub, Complex.sin_two_mul]; ring)
  rw [hl_trig]; dsimp [f4IdentityVecCase1]; ring

theorem f4IdentityField_eq_universalIdentityField_case2 {q : ℂ} (hq : q ≠ 0) (x : Fin 4 → ℂ) :
    (fun k ↦ (f4IdentityDenomCase2 q x)⁻¹ * f4IdentityVecCase2 x k) =
      universalIdentityField (1 / (4 * q)) (36 * q) (f4Multiplicity 0 (-4 * q)) f4PosConfig x := by
  rw [universalIdentityField_apply, f4IdentityDenomCase2_eq_neg_half_universalDenominator]
  ext k; rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, sum_f4PosConfig]
  suffices hnum : ((f4PosList.map fun t ↦
      (f4Multiplicity 0 (-4 * q) (f4TupleVec t) *
        Complex.sin (2 * stdComplexBilin 4 (f4TupleVec t) x)) • f4TupleVec t).sum) k =
      (-8 * q) * f4IdentityVecCase2 x k by
    change _ = _ * (f4PosList.map fun t ↦
      ((f4Multiplicity 0 (-4 * q) (f4TupleVec t) *
        Complex.sin (2 * stdComplexBilin 4 (f4TupleVec t) x)) • f4TupleVec t) k).sum
    rw [list_sum_apply_fin4, hnum]
    set H := universalDenominator (36 * q) (f4Multiplicity 0 (-4 * q)) f4PosConfig x
    by_cases hH : H = 0
    · simp [hH]
    · field_simp [hq, hH]; ring
  dsimp only [f4PosList_def]; rw [List.map_append, List.sum_append, Pi.add_apply]
  have hl0 : ((f4LongPosList.map fun t ↦
      (f4Multiplicity 0 (-4 * q) (f4TupleVec t) *
        Complex.sin (2 * stdComplexBilin 4 (f4TupleVec t) x)) • f4TupleVec t).sum) k = 0 := by
    have hz : (f4LongPosList.map fun t ↦
        (f4Multiplicity 0 (-4 * q) (f4TupleVec t) *
          Complex.sin (2 * stdComplexBilin 4 (f4TupleVec t) x)) • f4TupleVec t) =
        f4LongPosList.map fun _ ↦ (0 : Fin 4 → ℂ) :=
      List.map_congr_left fun t ht ↦ by
        rw [f4Multiplicity_long (List.mem_append_left _ ht), zero_mul, zero_smul]
    rw [hz]; simp
  have hs_k : ((f4ShortPosList.map fun t ↦
      (f4Multiplicity 0 (-4 * q) (f4TupleVec t) *
        Complex.sin (2 * stdComplexBilin 4 (f4TupleVec t) x)) • f4TupleVec t).sum) k =
      (-4 * q) * (f4ShortPosList.map fun t ↦
        Complex.sin (quadEval t x) * f4TupleVec t k).sum := by
    rw [list_sum_smul_f4TupleVec_apply, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun t ht ↦ by
      rw [f4Multiplicity_short (List.mem_append_left _ ht), mul_assoc])
  rw [hl0, add_zero, hs_k, f4ShortPosList_sin_quadEval_sum]
  dsimp [f4IdentityVecCase2]; ring

/-- **Proposition 8.3 (Case 1, `r = -2q ≠ 0`)** (`\label{e for F4.new formula}`,
`main.tex:2578-2586`): $B = h(x)^{-1} \sum_{k=1}^4 B^k(x) F_k(x) = I_4$ at every
$x \in \mathrm{TrigAnalyticDomain}(F_4^+)$ with $h(x) \neq 0$. -/
theorem f4IdentityMatrix_eq_one_r_eq_neg_two_q {q r : ℂ} (hr : r = -2 * q) (hq : q ≠ 0)
    {x : Fin 4 → ℂ} (hx : x ∈ TrigAnalyticDomain (stdComplexBilin 4) f4PosConfig)
    (hh : f4IdentityDenomCase1 q x ≠ 0) :
    (f4IdentityDenomCase1 q x)⁻¹ •
        (∑ k : Fin 4, f4IdentityVecCase1 x k •
          thirdDerivMatrix (coordTrigPrepotential f4PosConfig (f4Multiplicity q r)) x k) = 1 ∧
      IsIdentityFieldAt (coordTrigPrepotential f4PosConfig (f4Multiplicity q r))
        (fun y k ↦ (f4IdentityDenomCase1 q y)⁻¹ * f4IdentityVecCase1 y k) x := by
  subst hr
  have hx_reg := trigAnalyticDomain_subset_trigRegDomain _ _ hx
  have hH_ne : universalDenominator 0 (f4Multiplicity q (-2 * q)) f4PosConfig x ≠ 0 := by
    intro h0; apply hh; rw [f4IdentityDenomCase1_eq_neg_universalDenominator, h0, neg_zero]
  have hc₀_ne : (-1 / (4 * q) : ℂ) ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hq)
  have hid_u := isIdentityFieldAt_universalIdentityField_of_sum_identity hx hc₀_ne hH_ne
    (fun u v ↦ by
      rw [f4Pos_universal_identity_sum_case1 q hx_reg u v]
      congr 1; field_simp [hq])
  have hvec_eq : (fun y k ↦ (f4IdentityDenomCase1 q y)⁻¹ * f4IdentityVecCase1 y k) =
      universalIdentityField (-1 / (4 * q)) 0 (f4Multiplicity q (-2 * q)) f4PosConfig :=
    funext fun y ↦ f4IdentityField_eq_universalIdentityField_case1 hq y
  have hid : IsIdentityFieldAt (coordTrigPrepotential f4PosConfig (f4Multiplicity q (-2 * q)))
      (fun y k ↦ (f4IdentityDenomCase1 q y)⁻¹ * f4IdentityVecCase1 y k) x := by
    rwa [hvec_eq]
  have hcomm := (satisfiesCommutativityOn_iff _ _).mp
    (satisfiesCommutativityOn_f4Pos (q := q) (r := -2 * q) (Or.inl rfl)) x hx
  have hlin1 := (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField hcomm hid).2
  refine ⟨?_, hid⟩
  rw [Finset.smul_sum]
  exact (Finset.sum_congr rfl fun k _ ↦ smul_smul _ _ _).trans hlin1

/-- **Proposition 8.3 (Case 2, `r = -4q ≠ 0`)** (`\label{e for F4.new formula}`,
`main.tex:2588-2597`): $B = h(x)^{-1} \sum_{k=1}^4 B^k(x) F_k(x) = I_4$ at every
$x \in \mathrm{TrigAnalyticDomain}(F_4^+)$ with $h(x) \neq 0$. -/
theorem f4IdentityMatrix_eq_one_r_eq_neg_four_q {q r : ℂ} (hr : r = -4 * q) (hq : q ≠ 0)
    {x : Fin 4 → ℂ} (hx : x ∈ TrigAnalyticDomain (stdComplexBilin 4) f4PosConfig)
    (hh : f4IdentityDenomCase2 q x ≠ 0) :
    (f4IdentityDenomCase2 q x)⁻¹ •
        (∑ k : Fin 4, f4IdentityVecCase2 x k •
          thirdDerivMatrix (coordTrigPrepotential f4PosConfig (f4Multiplicity q r)) x k) = 1 ∧
      IsIdentityFieldAt (coordTrigPrepotential f4PosConfig (f4Multiplicity q r))
        (fun y k ↦ (f4IdentityDenomCase2 q y)⁻¹ * f4IdentityVecCase2 y k) x := by
  subst hr
  have hx_reg := trigAnalyticDomain_subset_trigRegDomain _ _ hx
  have hH_ne : universalDenominator (36 * q) (f4Multiplicity 0 (-4 * q)) f4PosConfig x ≠ 0 := by
    intro h0; apply hh; rw [f4IdentityDenomCase2_eq_neg_half_universalDenominator, h0, mul_zero]
  have hc₀_ne : (1 / (4 * q) : ℂ) ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hq)
  have hid_u := isIdentityFieldAt_universalIdentityField_of_sum_identity hx hc₀_ne hH_ne
    (fun u v ↦ by
      rw [f4Pos_universal_identity_sum_case2 q hx_reg u v]
      congr 1; field_simp [hq])
  have hvec_eq : (fun y k ↦ (f4IdentityDenomCase2 q y)⁻¹ * f4IdentityVecCase2 y k) =
      universalIdentityField (1 / (4 * q)) (36 * q) (f4Multiplicity 0 (-4 * q)) f4PosConfig :=
    funext fun y ↦ f4IdentityField_eq_universalIdentityField_case2 hq y
  have hid : IsIdentityFieldAt (coordTrigPrepotential f4PosConfig (f4Multiplicity q (-4 * q)))
      (fun y k ↦ (f4IdentityDenomCase2 q y)⁻¹ * f4IdentityVecCase2 y k) x := by
    rwa [hvec_eq]
  have hcomm := (satisfiesCommutativityOn_iff _ _).mp
    (satisfiesCommutativityOn_f4Pos (q := q) (r := -4 * q) (Or.inr rfl)) x hx
  have hlin1 := (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField hcomm hid).2
  refine ⟨?_, hid⟩
  rw [Finset.smul_sum]
  exact (Finset.sum_congr rfl fun k _ ↦ smul_smul _ _ _).trans hlin1

/-- Parameters `(c₀, H₀, qBar, rBar)` for the two commuting branches of $F_4^+$ and its projections:
Case 1 (`r = -2q`) and Case 2 (`r = -4q`). -/
@[expose]
def f4UniversalParams (q r : ℂ) : ℂ × ℂ × ℂ × ℂ :=
  by classical exact
    if r = -2 * q then (-1 / (4 * q), 0, q, -2 * q) else (1 / (4 * q), 36 * q, 0, -4 * q)
theorem f4UniversalParams_def (q r : ℂ) :
    f4UniversalParams q r = (by classical exact
      if r = -2 * q then (-1 / (4 * q), 0, q, -2 * q) else (1 / (4 * q), 36 * q, 0, -4 * q)) := rfl

theorem hid_F4_of_f4UniversalParams {q r : ℂ} (hqr : r = -2 * q ∨ r = -4 * q) (hq : q ≠ 0) :
    let P := f4UniversalParams q r
    ∀ x ∈ TrigAnalyticDomain (stdComplexBilin 4) f4PosConfig,
      universalDenominator P.2.1 (f4Multiplicity P.2.2.1 P.2.2.2) f4PosConfig x ≠ 0 →
        IsIdentityFieldAt (coordTrigPrepotential f4PosConfig (f4Multiplicity q r))
          (universalIdentityField P.1 P.2.1 (f4Multiplicity P.2.2.1 P.2.2.2) f4PosConfig) x := by
  classical
  dsimp [f4UniversalParams]
  by_cases h2 : r = -2 * q
  · simp only [h2, ↓reduceIte]; intro x hx hH
    have hc₀ : (-1 / (4 * q) : ℂ) ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hq)
    exact isIdentityFieldAt_universalIdentityField_of_sum_identity hx hc₀ hH fun u v ↦ by
      rw [f4Pos_universal_identity_sum_case1 q (trigAnalyticDomain_subset_trigRegDomain _ _ hx) u v]
      congr 1; field_simp [hq]
  · have h4 : r = -4 * q := hqr.resolve_left h2
    simp only [h2, ↓reduceIte]; subst h4; intro x hx hH
    have hc₀ : (1 / (4 * q) : ℂ) ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hq)
    exact isIdentityFieldAt_universalIdentityField_of_sum_identity hx hc₀ hH fun u v ↦ by
      rw [f4Pos_universal_identity_sum_case2 q (trigAnalyticDomain_subset_trigRegDomain _ _ hx) u v]
      congr 1; field_simp [hq]

/-- **Theorem 8.4** (`\label{WDVV and comm for F4 and restrictions}`, `main.tex:2607-2611`): when
$r = -2q$ or $r = -4q$ with $q \neq 0$, the trigonometric prepotentials for $F_4^+$ on
$\mathbb{C}^4$ and its 3-dimensional projections $(F_4, A_1)_1$ and $(F_4, A_1)_2$ on $\mathbb{C}^3$
all satisfy the metric WDVV equations `\eqref{WDVV with metric B form}` (with metric $B = I =
\sum_k e^k F_k$) at every point of `TrigAnalyticDomain` where the denominator $H$ is nonzero. -/
theorem satisfiesMetricWDVVAt_f4Pos_and_dim3_projections {q r : ℂ}
    (hqr : r = -2 * q ∨ r = -4 * q) (hq : q ≠ 0) :
    let P := f4UniversalParams q r
    (∀ x ∈ TrigAnalyticDomain (stdComplexBilin 4) f4PosConfig,
      universalDenominator P.2.1 (f4Multiplicity P.2.2.1 P.2.2.2) f4PosConfig x ≠ 0 →
        SatisfiesMetricWDVVAt (coordTrigPrepotential f4PosConfig (f4Multiplicity q r)) 1 x) ∧
    (∀ ξ ∈ TrigAnalyticDomain (stdComplexBilin 3) f4ProjA11Config,
      universalDenominator P.2.1
        (restrictedMultiplicity f4PosConfig f4SubA11 f4FrameA11 (f4Multiplicity P.2.2.1 P.2.2.2))
        f4ProjA11Config ξ ≠ 0 →
        SatisfiesMetricWDVVAt (coordTrigPrepotential f4ProjA11Config (f4ProjA11Mult q r)) 1 ξ) ∧
    (∀ ξ ∈ TrigAnalyticDomain (stdComplexBilin 3) f4ProjA12Config,
      universalDenominator P.2.1
        (restrictedMultiplicity f4PosConfig f4SubA12 f4FrameA12 (f4Multiplicity P.2.2.1 P.2.2.2))
        f4ProjA12Config ξ ≠ 0 →
        SatisfiesMetricWDVVAt (coordTrigPrepotential f4ProjA12Config (f4ProjA12Mult q r)) 1 ξ) := by
  classical
  intro P
  have hid_F4 := hid_F4_of_f4UniversalParams hqr hq
  have hcomm_proj := satisfiesCommutativityOn_f4Projections hqr
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hH
    have hcomm := (satisfiesCommutativityOn_iff _ _).mp (satisfiesCommutativityOn_f4Pos hqr) x hx
    exact (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField hcomm
      (hid_F4 x hx hH)).1
  · intro ξ hξ hH
    have hcomm := (satisfiesCommutativityOn_iff _ _).mp hcomm_proj.1 ξ hξ
    have hS : ∀ β ∈ ({f4Simple3} : Finset (Fin 4 → ℂ)),
        ∃ b ∈ f4SimpleQuadList, f4TupleVec b = β := fun β hβ ↦ by
      rw [Finset.mem_singleton.mp hβ]; exact ⟨(0, 0, 0, 2), by decide, rfl⟩
    have hsub : f4SubA11 = f4GenSubsystem {f4Simple3} := by dsimp [f4SubA11_def]
    have hid := isIdentityFieldAt_f4GenSubsystem hS f4FrameA11_orthonormal_and_span.1
      (hsub ▸ f4FrameA11_orthonormal_and_span.2) hid_F4
      (by dsimp only [f4ProjA11Config_def] at hξ; rwa [← hsub])
      (by dsimp only [f4ProjA11Config_def] at hH; rwa [← hsub])
    have hid' : IsIdentityFieldAt (coordTrigPrepotential f4ProjA11Config (f4ProjA11Mult q r))
        (universalIdentityField P.1 P.2.1
          (restrictedMultiplicity f4PosConfig f4SubA11 f4FrameA11
            (f4Multiplicity P.2.2.1 P.2.2.2)) f4ProjA11Config) ξ := by
      dsimp only [f4ProjA11Config_def, f4ProjA11Mult_def]; rwa [hsub]
    exact (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField hcomm hid').1
  · intro ξ hξ hH
    have hcomm := (satisfiesCommutativityOn_iff _ _).mp hcomm_proj.2.1 ξ hξ
    have hS : ∀ β ∈ ({f4Simple2} : Finset (Fin 4 → ℂ)),
        ∃ b ∈ f4SimpleQuadList, f4TupleVec b = β := fun β hβ ↦ by
      rw [Finset.mem_singleton.mp hβ]; exact ⟨(0, 0, 2, -2), by decide, rfl⟩
    have hsub : f4SubA12 = f4GenSubsystem {f4Simple2} := by dsimp [f4SubA12_def]
    have hid := isIdentityFieldAt_f4GenSubsystem hS f4FrameA12_orthonormal_and_span.1
      (hsub ▸ f4FrameA12_orthonormal_and_span.2) hid_F4
      (by dsimp only [f4ProjA12Config_def] at hξ; rwa [← hsub])
      (by dsimp only [f4ProjA12Config_def] at hH; rwa [← hsub])
    have hid' : IsIdentityFieldAt (coordTrigPrepotential f4ProjA12Config (f4ProjA12Mult q r))
        (universalIdentityField P.1 P.2.1
          (restrictedMultiplicity f4PosConfig f4SubA12 f4FrameA12
            (f4Multiplicity P.2.2.1 P.2.2.2)) f4ProjA12Config) ξ := by
      dsimp only [f4ProjA12Config_def, f4ProjA12Mult_def]; rwa [hsub]
    exact (satisfiesMetricWDVVAt_one_of_commutativity_and_identityField hcomm hid').1

private lemma ne_zero_of_mem_f4Proj3D :
    (∀ γ ∈ f4ProjA11Config, γ ≠ 0) ∧ (∀ γ ∈ f4ProjA12Config, γ ≠ 0) := by
  classical
  have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  refine ⟨?_, ?_⟩
  · intro γ hγ h0
    dsimp [f4ProjA11Config_def, restrictedConfig_def] at hγ
    rcases Finset.mem_image.mp hγ with ⟨α, hα, rfl⟩
    apply (Finset.mem_sdiff.mp hα).2
    have hc0 := congrFun h0 0; have hc1 := congrFun h0 1; have hc2 := congrFun h0 2
    simp only [projCoord_apply, f4FrameA11_def, stdComplexBilin_apply, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Pi.zero_apply] at hc0 hc1 hc2
    have hα_eq : α = (α 3) • f4Simple3 := by
      ext i; fin_cases i <;> (dsimp [f4Simple3_def, f4TupleVec_def]; push_cast)
      · linear_combination hc0
      · linear_combination hc1
      · linear_combination hc2
      · ring
    dsimp [f4SubA11_def, f4GenSubsystem_def]
    refine mem_subsystemOfSubspace.mpr ⟨(Finset.mem_sdiff.mp hα).1, ?_⟩
    rw [hα_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_singleton_self _))
  · intro γ hγ h0
    dsimp [f4ProjA12Config_def, restrictedConfig_def] at hγ
    rcases Finset.mem_image.mp hγ with ⟨α, hα, rfl⟩
    apply (Finset.mem_sdiff.mp hα).2
    have hc0 := congrFun h0 0; have hc1 := congrFun h0 1; have hc2 := congrFun h0 2
    simp only [projCoord_apply, f4FrameA12_def, stdComplexBilin_apply, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Pi.zero_apply] at hc0 hc1 hc2
    have hc2' : (α 2 + α 3) * (1 / ((Real.sqrt 2 : ℝ) : ℂ)) = 0 := by linear_combination hc2
    have hc2'' : α 2 + α 3 = 0 := (mul_eq_zero.mp hc2').resolve_right (one_div_ne_zero h2ne)
    have hα_eq : α = (α 2) • f4Simple2 := by
      ext i; fin_cases i <;> (dsimp [f4Simple2_def, f4TupleVec_def]; push_cast)
      · linear_combination hc0
      · linear_combination hc1
      · ring
      · linear_combination hc2''
    dsimp [f4SubA12_def, f4GenSubsystem_def]
    refine mem_subsystemOfSubspace.mpr ⟨(Finset.mem_sdiff.mp hα).1, ?_⟩
    rw [hα_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_singleton_self _))

/-- Non-vacuity witness for **Proposition 8.3** and **Theorem 8.4**: for every $q \neq 0$ and
$r \in \{-2q, -4q\}$, there exist regular points in `TrigAnalyticDomain` of $F_4^+$,
$(F_4, A_1)_1$, and $(F_4, A_1)_2$ where $H \neq 0$ and `SatisfiesMetricWDVVAt` holds. -/
theorem f4IdentityAndWDVV_nonvacuous {q r : ℂ}
    (hqr : r = -2 * q ∨ r = -4 * q) (hq : q ≠ 0) :
    let P := f4UniversalParams q r
    (∃ x ∈ TrigAnalyticDomain (stdComplexBilin 4) f4PosConfig,
      universalDenominator P.2.1 (f4Multiplicity P.2.2.1 P.2.2.2) f4PosConfig x ≠ 0 ∧
        SatisfiesMetricWDVVAt (coordTrigPrepotential f4PosConfig (f4Multiplicity q r)) 1 x) ∧
    (∃ ξ ∈ TrigAnalyticDomain (stdComplexBilin 3) f4ProjA11Config,
      universalDenominator P.2.1
        (restrictedMultiplicity f4PosConfig f4SubA11 f4FrameA11 (f4Multiplicity P.2.2.1 P.2.2.2))
        f4ProjA11Config ξ ≠ 0 ∧
        SatisfiesMetricWDVVAt (coordTrigPrepotential f4ProjA11Config (f4ProjA11Mult q r)) 1 ξ) ∧
    (∃ ξ ∈ TrigAnalyticDomain (stdComplexBilin 3) f4ProjA12Config,
      universalDenominator P.2.1
        (restrictedMultiplicity f4PosConfig f4SubA12 f4FrameA12 (f4Multiplicity P.2.2.1 P.2.2.2))
        f4ProjA12Config ξ ≠ 0 ∧
        SatisfiesMetricWDVVAt (coordTrigPrepotential f4ProjA12Config (f4ProjA12Mult q r)) 1 ξ) := by
  classical
  intro P
  let xStar : Fin 4 → ℂ := ![((Real.pi / 2 : ℝ) : ℂ), 0, 0, 0]
  have hH_star :
      universalDenominator P.2.1 (f4Multiplicity P.2.2.1 P.2.2.2) f4PosConfig xStar ≠ 0 := by
    have hs_pi4 : Complex.sin (1 / 2 * ((Real.pi : ℂ) / 2)) ^ 2 = (1 / 2 : ℂ) := by
      rw [show (1 : ℂ) / 2 * ((Real.pi : ℂ) / 2) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sin, Real.sin_pi_div_four, ← Complex.ofReal_pow,
        div_pow, Real.sq_sqrt two_pos.le]; norm_num
    have eval_short : (f4ShortPosList.map fun t ↦
        Complex.sin (stdComplexBilin 4 (f4TupleVec t) xStar) ^ 2).sum = 5 := by
      dsimp only [f4ShortPosList_def]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        stdComplexBilin_apply, Fin.sum_univ_four]
      dsimp [f4TupleVec_def, xStar]; push_cast
      simp only [mul_zero, add_zero, hs_pi4]; norm_num
    have eval_long : (f4LongPosList.map fun t ↦
        Complex.sin (stdComplexBilin 4 (f4TupleVec t) xStar) ^ 2).sum = 6 := by
      dsimp only [f4LongPosList_def]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        stdComplexBilin_apply, Fin.sum_univ_four]
      dsimp [f4TupleVec_def, xStar]; push_cast
      simp only [mul_zero, add_zero]; norm_num
    dsimp [P, f4UniversalParams]
    by_cases h2 : r = -2 * q
    · simp only [h2, ↓reduceIte, universalDenominator_apply, zero_add, sum_f4PosConfig]
      dsimp only [f4PosList_def]; rw [List.map_append, List.sum_append]
      have hs : (f4ShortPosList.map fun t ↦
          f4Multiplicity q (-2 * q) (f4TupleVec t) *
            Complex.sin (stdComplexBilin 4 (f4TupleVec t) xStar) ^ 2).sum = (-2 * q) * 5 := by
        rw [← eval_short, ← List.sum_map_mul_left]
        exact congrArg List.sum (List.map_congr_left fun t ht ↦ by
          rw [f4Multiplicity_short (List.mem_append_left _ ht)])
      have hl : (f4LongPosList.map fun t ↦
          f4Multiplicity q (-2 * q) (f4TupleVec t) *
            Complex.sin (stdComplexBilin 4 (f4TupleVec t) xStar) ^ 2).sum = q * 6 := by
        rw [← eval_long, ← List.sum_map_mul_left]
        exact congrArg List.sum (List.map_congr_left fun t ht ↦ by
          rw [f4Multiplicity_long (List.mem_append_left _ ht)])
      rw [hs, hl]; intro h0; apply hq; linear_combination (-1 / 4 : ℂ) * h0
    · simp only [h2, ↓reduceIte]; intro h0
      have hd0 : f4IdentityDenomCase2 q xStar = 0 := by
        rw [f4IdentityDenomCase2_eq_neg_half_universalDenominator, h0, mul_zero]
      dsimp [f4IdentityDenomCase2, xStar] at hd0
      rw [Fin.sum_univ_four, Fin.prod_univ_four] at hd0
      have hcpi : Complex.cos (2 * ((Real.pi / 2 : ℝ) : ℂ)) = -1 := by
        rw [show 2 * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) by push_cast; ring,
          ← Complex.ofReal_cos, Real.cos_pi]; norm_num
      have hcp2 : Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
        rw [← Complex.ofReal_cos, Real.cos_pi_div_two]; norm_num
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, mul_zero, Complex.cos_zero, hcpi, hcp2, zero_mul] at hd0
      exact hq (by linear_combination (-1 / 8 : ℂ) * hd0)
  have him_f4 : ∀ α ∈ f4PosConfig, (stdComplexBilin 4 α xStar).im = 0 := by
    intro α hα; rcases mem_f4PosConfig_iff.mp hα with ⟨t, _, rfl⟩
    simp [stdComplexBilin_apply, Fin.sum_univ_four, f4TupleVec_def, xStar]
  have hmain := satisfiesMetricWDVVAt_f4Pos_and_dim3_projections hqr hq
  have h0_3d := ne_zero_of_mem_f4Proj3D
  let ξStar : Fin 3 → ℂ := ![((Real.pi / 2 : ℝ) : ℂ), 0, 0]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx, hH⟩ := exists_mem_trigAnalyticDomain_and_ne_zero_of_im_eq_zero
      ne_zero_of_mem_f4PosConfig (continuous_universalDenominator _ _ _).continuousAt
      hH_star him_f4
    exact ⟨x, hx, hH, hmain.1 x hx hH⟩
  · have hemb : embedCoord f4FrameA11 ξStar = xStar := by
      ext i; fin_cases i <;>
        (rw [embedCoord_apply, Fin.sum_univ_three]; dsimp [f4FrameA11_def, ξStar, xStar]; ring)
    have hBA : f4SubA11 ⊆ f4PosConfig := fun _ hβ ↦ (mem_subsystemOfSubspace.mp hβ).1
    have hf_in : ∀ p : Fin 3, f4FrameA11 p ∈ orthogonalSubspace f4SubA11 := fun p ↦ by
      rw [← f4FrameA11_orthonormal_and_span.2]; exact Submodule.subset_span ⟨p, rfl⟩
    obtain ⟨ξ, hξ, hH⟩ := exists_mem_trigAnalyticDomain_and_ne_zero_of_im_eq_zero h0_3d.1
      (continuous_universalDenominator _ _ _).continuousAt
      (by dsimp [f4ProjA11Config_def]; rw [← universalDenominator_embedCoord_eq hBA hf_in, hemb]
          exact hH_star)
      (fun γ hγ ↦ by
        dsimp [f4ProjA11Config_def, restrictedConfig_def] at hγ
        rcases Finset.mem_image.mp hγ with ⟨α, hα, rfl⟩
        rw [← stdComplexBilin_embedCoord, hemb]; exact him_f4 α (Finset.mem_sdiff.mp hα).1)
    exact ⟨ξ, hξ, hH, hmain.2.1 ξ hξ hH⟩
  · have hemb : embedCoord f4FrameA12 ξStar = xStar := by
      ext i; fin_cases i <;>
        (rw [embedCoord_apply, Fin.sum_univ_three]; dsimp [f4FrameA12_def, ξStar, xStar]; ring)
    have hBA : f4SubA12 ⊆ f4PosConfig := fun _ hβ ↦ (mem_subsystemOfSubspace.mp hβ).1
    have hf_in : ∀ p : Fin 3, f4FrameA12 p ∈ orthogonalSubspace f4SubA12 := fun p ↦ by
      rw [← f4FrameA12_orthonormal_and_span.2]; exact Submodule.subset_span ⟨p, rfl⟩
    obtain ⟨ξ, hξ, hH⟩ := exists_mem_trigAnalyticDomain_and_ne_zero_of_im_eq_zero h0_3d.2
      (continuous_universalDenominator _ _ _).continuousAt
      (by dsimp [f4ProjA12Config_def]; rw [← universalDenominator_embedCoord_eq hBA hf_in, hemb]
          exact hH_star)
      (fun γ hγ ↦ by
        dsimp [f4ProjA12Config_def, restrictedConfig_def] at hγ
        rcases Finset.mem_image.mp hγ with ⟨α, hα, rfl⟩
        rw [← stdComplexBilin_embedCoord, hemb]; exact him_f4 α (Finset.mem_sdiff.mp hα).1)
    exact ⟨ξ, hξ, hH, hmain.2.2 ξ hξ hH⟩
end Proposition83AndTheorem84
end
end Papers.arxiv_2210_03111
