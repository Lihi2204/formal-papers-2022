module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Alan D. Sokal, "Classical
   continued fractions for some multivariate polynomials generalizing the Genocchi and median
   Genocchi numbers", arXiv:2212.07232, https://arxiv.org/abs/2212.07232, DOI:
   https://doi.org/10.1016/j.aam.2024.102756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07232.Polynomials

/-!
# Appendix A Initial J-Fraction Polynomials and DP Evaluation (`n ≤ 5`)

Formalizes Appendix A initial J-fraction polynomials `γ_0`, `β_1`, `γ_1`, `β_2 = D`, and `N`
(`L12075--12110`) and verified open-strand dynamic-programming evaluation of `xylamPoly x y lam n`
for `0 ≤ n ≤ 5` from Deb and Sokal (`arXiv:2212.07232v1`) under standard Lean axioms.
-/

namespace Papers.arxiv_2212_07232

public section
/-! ### Appendix A initial J-fraction polynomials `γ_0, β_1, γ_1, β_2 = D`, and `N` -/

section Definitions
variable {R : Type*} [CommRing R]

/-- Initial J-fraction coefficient `γ_0 = λ x (λ x + y)` (Appendix A, L12076). -/
def xylamGamma0 (x y lam : R) : R := lam * x * (lam * x + y)
theorem xylamGamma0_def (x y lam : R) : xylamGamma0 x y lam = lam * x * (lam * x + y) := by rfl
/-- Initial J-fraction coefficient `β_1 = λ x y (λ + x) (λ + y)` (Appendix A, L12077). -/
def xylamBeta1 (x y lam : R) : R := lam * x * y * (lam + x) * (lam + y)
theorem xylamBeta1_def (x y lam : R) :
    xylamBeta1 x y lam = lam * x * y * (lam + x) * (lam + y) := by rfl
/-- Initial J-fraction coefficient `γ_1 = (1 + λ) (λ + x + y + x y)` (Appendix A, L12078). -/
def xylamGamma1 (x y lam : R) : R := (1 + lam) * (lam + x + y + x * y)
theorem xylamGamma1_def (x y lam : R) :
    xylamGamma1 x y lam = (1 + lam) * (lam + x + y + x * y) := by rfl
/-- Denominator polynomial `D(x, y, λ)` of `γ_2 = N / D` (Appendix A, L12107--12110). -/
def xylamDenD (x y lam : R) : R :=
  lam ^ 3 * (1 + x * y) + lam ^ 2 * (2 + x + x ^ 2 + y + 4 * x * y + y ^ 2) +
    lam * (1 + 3 * x + x ^ 2 + 3 * y + 4 * x * y + x ^ 2 * y + y ^ 2 + x * y ^ 2 + x ^ 2 * y ^ 2) +
    2 * (x + y) * (1 + x * y)
theorem xylamDenD_def (x y lam : R) : xylamDenD x y lam =
    lam ^ 3 * (1 + x * y) + lam ^ 2 * (2 + x + x ^ 2 + y + 4 * x * y + y ^ 2) +
      lam * (1 + 3 * x + x ^ 2 + 3 * y + 4 * x * y + x ^ 2 * y + y ^ 2 + x * y ^ 2 +
        x ^ 2 * y ^ 2) + 2 * (x + y) * (1 + x * y) := by rfl
/-- Second J-fraction coefficient `β_2(x, y, λ)` (Appendix A, L12079--12083), equal to `D`. -/
def xylamBeta2 (x y lam : R) : R := xylamDenD x y lam
theorem xylamBeta2_def (x y lam : R) : xylamBeta2 x y lam = xylamDenD x y lam := by rfl
/-- Numerator polynomial `N(x, y, λ)` of `γ_2 = N / D` (Appendix A, L12094--12103). -/
def xylamNumN (x y lam : R) : R :=
  (1 + lam) * (lam ^ 4 * (1 + x * y) +
    lam ^ 3 * (5 + x + 2 * x ^ 2 + y + 10 * x * y + 2 * y ^ 2 + x ^ 2 * y ^ 2) +
    lam ^ 2 * (7 + 8 * x + 8 * x ^ 2 + 8 * y + 26 * x * y + 4 * x ^ 2 * y + 2 * x ^ 3 * y +
      8 * y ^ 2 + 4 * x * y ^ 2 + 7 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3) +
    lam * (3 + 15 * x + 8 * x ^ 2 + 2 * x ^ 3 + 15 * y + 22 * x * y + 18 * x ^ 2 * y +
      5 * x ^ 3 * y + 8 * y ^ 2 + 18 * x * y ^ 2 + 13 * x ^ 2 * y ^ 2 + x ^ 3 * y ^ 2 +
      2 * y ^ 3 + 5 * x * y ^ 3 + x ^ 2 * y ^ 3) +
    (8 * x + 2 * x ^ 2 + 2 * x ^ 3 + 8 * y + 5 * x * y + 18 * x ^ 2 * y + x ^ 3 * y + 2 * y ^ 2 +
      18 * x * y ^ 2 + 4 * x ^ 2 * y ^ 2 + 4 * x ^ 3 * y ^ 2 + 2 * y ^ 3 + x * y ^ 3 +
      4 * x ^ 2 * y ^ 3 + x ^ 3 * y ^ 3))
theorem xylamNumN_def (x y lam : R) : xylamNumN x y lam =
    (1 + lam) * (lam ^ 4 * (1 + x * y) +
      lam ^ 3 * (5 + x + 2 * x ^ 2 + y + 10 * x * y + 2 * y ^ 2 + x ^ 2 * y ^ 2) +
      lam ^ 2 * (7 + 8 * x + 8 * x ^ 2 + 8 * y + 26 * x * y + 4 * x ^ 2 * y + 2 * x ^ 3 * y +
        8 * y ^ 2 + 4 * x * y ^ 2 + 7 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3) +
      lam * (3 + 15 * x + 8 * x ^ 2 + 2 * x ^ 3 + 15 * y + 22 * x * y + 18 * x ^ 2 * y +
        5 * x ^ 3 * y + 8 * y ^ 2 + 18 * x * y ^ 2 + 13 * x ^ 2 * y ^ 2 + x ^ 3 * y ^ 2 +
        2 * y ^ 3 + 5 * x * y ^ 3 + x ^ 2 * y ^ 3) +
      (8 * x + 2 * x ^ 2 + 2 * x ^ 3 + 8 * y + 5 * x * y + 18 * x ^ 2 * y + x ^ 3 * y +
        2 * y ^ 2 + 18 * x * y ^ 2 + 4 * x ^ 2 * y ^ 2 + 4 * x ^ 3 * y ^ 2 + 2 * y ^ 3 +
        x * y ^ 3 + 4 * x ^ 2 * y ^ 3 + x ^ 3 * y ^ 3)) := by rfl

end Definitions

/-! ### Verified open-strand DP evaluation of `xylamPoly x y lam n` (`n ≤ 5`) -/

private theorem ite_t {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private theorem ite_f {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

section DP
open Equiv (Perm)
open Fin (snoc init last castSucc castLE castLE_inj init_snoc eq_castSucc_or_eq_last
  eq_castSucc_of_ne_last castSucc_inj castSucc_lt_last le_last castSucc_ne_last
  castSucc_lt_castSucc_iff castSucc_le_castSucc_iff snoc_last snoc_castSucc snoc_init_self
  lt_def le_def card_Iio univ_castSuccEmb)
open Finset (mem_filter mem_image mem_image_of_mem mem_univ mem_insert mem_Iio mem_union
  mem_erase card_fin card_univ card_image_of_injective card_image_of_injOn card_union_of_disjoint
  card_le_card card_insert_of_notMem insert_subset_iff card_bij sum_congr sum_mul mul_sum
  sum_comm sum_eq_single sum_singleton sum_filter add_sum_erase disjoint_left
  eq_of_subset_of_card_le max'_mem le_max' max'_le)

private def lEq : List ℕ → List ℕ → Bool
  | [], [] => true | x :: xs, y :: ys => (x == y) && lEq xs ys | _, _ => false
private def lLt : List ℕ → List ℕ → Bool
  | [], _ :: _ => true | x :: xs, y :: ys => if x == y then lLt xs ys else x.blt y | _, [] => false
private theorem lEq_iff (xs ys : List ℕ) : lEq xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [lEq] | cons _ _ ih => cases ys <;> simp [lEq, ih]
private abbrev G3D := List (List (List ℕ))
private def adR : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => (x + y) :: adR xs ys | xs, [] => xs | [], ys => ys
private def adP : List (List ℕ) → List (List ℕ) → List (List ℕ)
  | r1 :: rs1, r2 :: rs2 => adR r1 r2 :: adP rs1 rs2 | rs1, [] => rs1 | [], rs2 => rs2
private def adG : G3D → G3D → G3D
  | p1 :: ps1, p2 :: ps2 => adP p1 p2 :: adG ps1 ps2 | ps1, [] => ps1 | [], rs2 => rs2
private def shG (da de dc : Bool) (g : G3D) : G3D :=
  let g1 := if dc then g.map (·.map (0 :: ·)) else g
  let g2 := if de then g1.map ([] :: ·) else g1; if da then [] :: g2 else g2
private def evR {R : Type*} [CommRing R] (lam : R) : List ℕ → R
  | [] => 0 | c :: cs => (c : R) + lam * evR lam cs
private def evP {R : Type*} [CommRing R] (y lam : R) : List (List ℕ) → R
  | [] => 0 | r :: rs => evR lam r + y * evP y lam rs
private def evG {R : Type*} [CommRing R] (x y lam : R) : G3D → R
  | [] => 0 | p :: ps => evP y lam p + x * evG x y lam ps
private theorem evG_add {R : Type*} [CommRing R] (x y lam : R) (g1 g2 : G3D) :
    evG x y lam (adG g1 g2) = evG x y lam g1 + evG x y lam g2 := by
  have hR : ∀ r1 r2, evR lam (adR r1 r2) = evR lam r1 + evR lam r2 := fun r1 ↦ by
    induction r1 with
    | nil => intro r2; cases r2 <;> simp [adR, evR]
    | cons _ _ ih => intro r2; cases r2 <;> simp [adR, evR, ih]; ring
  have hP : ∀ p1 p2, evP y lam (adP p1 p2) = evP y lam p1 + evP y lam p2 := fun p1 ↦ by
    induction p1 with
    | nil => intro p2; cases p2 <;> simp [adP, evP]
    | cons _ _ ih => intro p2; cases p2 <;> simp [adP, evP, hR, ih]; ring
  induction g1 generalizing g2 with
  | nil => cases g2 <;> simp [adG, evG]
  | cons _ _ ih => cases g2 <;> simp [adG, evG, hP, ih]; ring
private theorem evG_sh {R : Type*} [CommRing R] (x y lam : R) (da de dc : Bool) (g : G3D) :
    evG x y lam (shG da de dc g) =
      (if da then x else 1) * (if de then y else 1) * (if dc then lam else 1) * evG x y lam g := by
  have hPl : ∀ p : List (List ℕ), evP y lam (p.map (0 :: ·)) = lam * evP y lam p := fun p ↦ by
    induction p with | nil => simp [evP] | cons _ _ ih => simp [evP, evR, ih]; ring
  have hG1 : ∀ g0 : G3D, evG x y lam (g0.map (·.map (0 :: ·))) = lam * evG x y lam g0 :=
    fun g0 ↦ by induction g0 with | nil => simp [evG] | cons _ _ ih => simp [evG, hPl, ih]; ring
  have hG2 : ∀ g0 : G3D, evG x y lam (g0.map ([] :: ·)) = y * evG x y lam g0 := fun g0 ↦ by
    induction g0 with | nil => simp [evG] | cons _ _ ih => simp [evG, evP, evR, ih]; ring
  dsimp only [shG]
  have sA : ∀ (b : Bool) g0, evG x y lam (if b then [] :: g0 else g0) =
      (if b then x else 1) * evG x y lam g0 := fun b _ ↦ by cases b <;> simp [evG, evP]
  have sE : ∀ (b : Bool) g0, evG x y lam (if b then g0.map ([] :: ·) else g0) =
      (if b then y else 1) * evG x y lam g0 := fun b _ ↦ by cases b <;> simp [hG2]
  have sC : ∀ (b : Bool) g0, evG x y lam (if b then g0.map (·.map (0 :: ·)) else g0) =
      (if b then lam else 1) * evG x y lam g0 := fun b _ ↦ by cases b <;> simp [hG1]
  rw [sA, sE, sC]; ring
private def mGo (x : List ℕ × G3D) (xs : List (List ℕ × G3D))
    (recXs : List (List ℕ × G3D) → List (List ℕ × G3D)) : List (List ℕ × G3D) → List (List ℕ × G3D)
  | [] => x :: xs | y :: ys' =>
    if lEq x.1 y.1 then (x.1, adG x.2 y.2) :: recXs ys'
    else if lLt x.1 y.1 then x :: recXs (y :: ys') else y :: mGo x xs recXs ys'
private def mAs : List (List ℕ × G3D) → List (List ℕ × G3D) → List (List ℕ × G3D)
  | [], ys => ys | x :: xs, ys => mGo x xs (mAs xs) ys
private def spA {α : Type} : List α → List α × List α
  | [] => ([], []) | x :: xs => let p := spA xs; (x :: p.2, p.1)
private def tMrg : ℕ → List (List (List ℕ × G3D)) → List (List ℕ × G3D)
  | _, [] => [] | _, [x] => x | 0, x :: xs => List.foldl mAs x xs
  | d + 1, xs => let p := spA xs; mAs (tMrg d p.1) (tMrg d p.2)
private def evK {R : Type*} [CommRing R] (x y lam : R) (key : List ℕ) : List (List ℕ × G3D) → R
  | [] => 0 | p :: ps => (if p.1 = key then evG x y lam p.2 else 0) + evK x y lam key ps
private theorem evK_mAs {R : Type*} [CommRing R] (x y lam : R) (key : List ℕ)
    (xs ys : List (List ℕ × G3D)) :
    evK x y lam key (mAs xs ys) = evK x y lam key xs + evK x y lam key ys := by
  induction xs generalizing ys with
  | nil => simp [mAs, evK]
  | cons a xs ih =>
    change evK x y lam key (mGo a xs (mAs xs) ys) = _
    induction ys with
    | nil => simp [mGo, evK]
    | cons b ys ihY =>
      dsimp only [mGo]; cases hab : lEq a.1 b.1
      · cases lLt a.1 b.1 <;> simp [evK, ihY, ih] <;> ring
      · have heq : a.1 = b.1 := (lEq_iff a.1 b.1).mp hab
        simp only [↓reduceIte, evK, ih, heq]
        by_cases h : b.1 = key <;> [simp [h, evG_add]; simp [h]]; ring
private theorem evK_tMrg {R : Type*} [CommRing R] (x y lam : R) (key : List ℕ)
    (d : ℕ) (xss : List (List (List ℕ × G3D))) :
    evK x y lam key (tMrg d xss) = (xss.map (evK x y lam key)).sum := by
  induction d generalizing xss with
  | zero =>
    rcases xss with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [tMrg, evK]
    · simp [tMrg]
    · have hf : ∀ init (ls : List (List (List ℕ × G3D))), evK x y lam key (ls.foldl mAs init) =
          evK x y lam key init + (ls.map (evK x y lam key)).sum := fun init ls ↦ by
        induction ls generalizing init with | nil => simp | cons _ _ ih => simp [ih, evK_mAs]; ring
      change evK x y lam key ((b :: rest).foldl mAs a) = _; rw [hf]; simp
  | succ d ih =>
    rcases xss with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp [tMrg, evK]
    · simp [tMrg]
    · have hs : ∀ ls : List (List (List ℕ × G3D)), ((spA ls).1.map (evK x y lam key)).sum +
          ((spA ls).2.map (evK x y lam key)).sum = (ls.map (evK x y lam key)).sum := fun ls ↦ by
        induction ls with
        | nil => simp [spA]
        | cons _ _ ihS => dsimp [spA]; simp only [List.map_cons, List.sum_cons]; rw [← ihS]; ring
      change evK x y lam key (mAs (tMrg d (spA (a :: b :: rest)).1)
        (tMrg d (spA (a :: b :: rest)).2)) = _
      rw [evK_mAs, ih, ih, hs]
private def hasN (v : ℕ) : List ℕ → Bool
  | [] => false | x :: xs => if x == v then true else hasN v xs
private def repA (i val : ℕ) : List ℕ → List ℕ
  | [] => [val] | x :: xs => if x == i then val :: xs else x :: repA i val xs
private def mxL (xs : List ℕ) : ℕ := xs.foldr max 0
private abbrev Tr := List ℕ × Bool × Bool × Bool
private def sEven (i mx1 : ℕ) (ends : List ℕ) : List ℕ → List Tr
  | [] => [] | v :: vs => if hasN v ends then sEven i mx1 ends vs else
      let r := mx1.ble v; let a := ends.isEmpty && (v == i)
      ((if v == i then ends else repA i v ends), a, r && !a, v == i) :: sEven i mx1 ends vs
private def sOddS (i : ℕ) : Bool → List ℕ → List ℕ → List Tr
  | _, _, [] => [] | f, pref, v :: suf =>
    ((if v == i then pref ++ suf else repA i v (pref ++ suf)), f, false, v == i) ::
      sOddS i false (pref ++ [v]) suf
private def sOdd (i : ℕ) (ends : List ℕ) : List Tr :=
  let s1 := sOddS i true [] ends
  if hasN i ends then s1 else (ends, ends.isEmpty, false, true) :: s1
private def dpL (D pos : ℕ) (isEven : Bool) (rem : List ℕ)
    (sts : List (List ℕ × G3D)) : List (List ℕ × G3D) :=
  match rem with
  | [] => sts | _ :: tail =>
    let parts := sts.map fun p ↦
      let ts := if isEven then sEven pos (if p.1.isEmpty then 0 else mxL p.1 + 1) p.1 rem
        else sOdd pos p.1
      tMrg 4 (ts.map fun t ↦ [(t.1, shG t.2.1 t.2.2.1 t.2.2.2 p.2)])
    dpL D (pos + 1) (!isEven) tail (tMrg D parts)
private def dpG (n : ℕ) : G3D :=
  (dpL 7 0 true (List.range' 0 (2 * n)) [([], [[[1]]])]).foldl
    (fun acc p ↦ if p.1.isEmpty then adG acc p.2 else acc) []
private def evTr {R : Type*} [CommRing R] (x y lam : R) (key : List ℕ) (t : Tr) : R :=
  if t.1 = key then (if t.2.1 then x else 1) * (if t.2.2.1 then y else 1) *
    (if t.2.2.2 then lam else 1) else 0
private theorem evK_sh {R : Type*} [CommRing R] (x y lam : R) (key : List ℕ)
    (g : G3D) (ts : List Tr) :
    (ts.map fun t ↦ evK x y lam key [(t.1, shG t.2.1 t.2.2.1 t.2.2.2 g)]).sum =
      (ts.map (evTr x y lam key)).sum * evG x y lam g := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, add_mul]; congr 1
    dsimp only [evK, evTr]; rw [add_zero]; simp only [evG_sh]; split_ifs <;> simp
private theorem hasN_iff (v : ℕ) (xs : List ℕ) : hasN v xs = true ↔ v ∈ xs := by
  induction xs with
  | nil => simp [hasN]
  | cons x _ ih =>
    dsimp [hasN]; cases h : (x == v)
    · simp [ih, show v ≠ x from fun h' ↦ by simp [h'] at h]
    · simp [beq_iff_eq.mp h]
private theorem evG_fold {R : Type*} [CommRing R] (x y lam : R) (sts : List (List ℕ × G3D))
    (init : G3D) :
    evG x y lam (sts.foldl (fun acc p ↦ if p.1.isEmpty then adG acc p.2 else acc) init) =
      evG x y lam init + evK x y lam [] sts := by
  induction sts generalizing init with
  | nil => simp [evK]
  | cons p sts ih =>
    dsimp only [List.foldl_cons]; rw [ih]; cases hp : p.1 with
    | nil => simp [evG_add, evK, hp]; ring | cons => simp [evK, hp]

private abbrev PDP (N m : ℕ) : Type :=
  {f : Fin m → Fin N // Function.Injective f ∧
    ∀ i : Fin m, (Even i.val → i.val ≤ (f i).val) ∧ (Odd i.val → (f i).val ≤ i.val)}
private instance instFintypePDP (N m : ℕ) : Fintype (PDP N m) := Subtype.fintype _
private abbrev imgF {N m : ℕ} (f : Fin m → Fin N) : Finset (Fin N) := Finset.univ.image f
private def pInit {N m : ℕ} (f : PDP N (m + 1)) : PDP N m :=
  ⟨init f.1, fun _ _ hij ↦ castSucc_inj.mp (f.2.1 hij), fun i ↦ f.2.2 i.castSucc⟩
private theorem imgF_snoc {N m : ℕ} (f0 : Fin m → Fin N) (v : Fin N) :
    imgF (snoc f0 v) = insert v (imgF f0) := by
  ext z; simp only [imgF, mem_image, mem_univ, true_and, mem_insert]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim (fun hz ↦ ⟨last m, by simp [hz]⟩)
    fun ⟨j, hj⟩ ↦ ⟨j.castSucc, by simp [hj]⟩⟩
  rcases eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · exact Or.inr ⟨j, by simpa using hi⟩
  · exact Or.inl (by simpa [eq_comm] using hi)
private theorem pLast_nmem {N m : ℕ} (f : PDP N (m + 1)) : f.1 (last m) ∉ imgF (pInit f).1 := by
  simp only [imgF, mem_image, mem_univ, true_and, pInit, init]
  rintro ⟨i, hi⟩; exact castSucc_ne_last i (f.2.1 hi)
private def wTo {N : ℕ} : (m : ℕ) → (Fin m → Fin N) → Fin N → Fin N
  | 0, _, x => x | m + 1, f, x =>
    let y := wTo m (init f) x; if y.val = m then wTo m (init f) (f (last m)) else y
private theorem wTo_snoc {N m : ℕ} (f : Fin m → Fin N) (v x : Fin N) :
    wTo (m + 1) (snoc f v) x = if (wTo m f x).val = m then wTo m f v else wTo m f x := by
  simp [wTo, init_snoc, snoc_last]
private theorem wTo_ge {N m : ℕ} (f : Fin m → Fin N) {x : Fin N} (hx : m ≤ x.val) :
    wTo m f x = x := by
  induction m with
  | zero => rfl | succ m ih => simp [wTo, ih (init f) (by omega), show x.val ≠ m by omega]
private def pRec {N m : ℕ} (f : Fin m → Fin N) (i : Fin m) : Prop := ∀ j : Fin m, j < i → f j < f i
private def pArec {N m : ℕ} (f : Fin m → Fin N) (i : Fin m) : Prop :=
  ∀ w : Fin N, (∀ j : Fin m, j ≤ i → f j ≠ w) → f i < w
private instance instDecPRec {N m : ℕ} (f : Fin m → Fin N) (i : Fin m) : Decidable (pRec f i) :=
  inferInstanceAs (Decidable (∀ j : Fin m, j < i → f j < f i))
private instance instDecPArec {N m : ℕ} (f : Fin m → Fin N) (i : Fin m) : Decidable (pArec f i) :=
  inferInstanceAs (Decidable (∀ w : Fin N, (∀ j : Fin m, j ≤ i → f j ≠ w) → f i < w))
private def pAC {N m : ℕ} (f : Fin m → Fin N) : ℕ := (Finset.univ.filter (pArec f)).card
private def pEC {N m : ℕ} (f : Fin m → Fin N) : ℕ :=
  (Finset.univ.filter fun i ↦ pRec f i ∧ ¬ pArec f i).card
private def pRes {N m : ℕ} (f : Fin m → Fin N) (k : ℕ) (hk : k ≤ m) : Fin k → Fin N :=
  fun i ↦ f ⟨i.val, lt_of_lt_of_le i.2 hk⟩
private def pCC {N m : ℕ} (f : Fin m → Fin N) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦
    (wTo i.val (pRes f i.val (le_of_lt i.2)) (f i)).val = i.val).card
private def fLt {N m : ℕ} (hm : m ≤ N) (f : Fin m → Fin N) : List (Fin N) :=
  ((List.finRange m).map (castLE hm)).filter fun u ↦ decide (u ∉ imgF f)
private def eOf {N m : ℕ} (hm : m ≤ N) (f : Fin m → Fin N) : List ℕ :=
  (fLt hm f).map fun u ↦ (wTo m f u).val
private theorem mem_fLt {N m : ℕ} (hm : m ≤ N) {f : Fin m → Fin N} {u : Fin N} :
    u ∈ fLt hm f ↔ u.val < m ∧ u ∉ imgF f := by
  simp only [fLt, List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun ⟨⟨k, hk⟩, hn⟩ ↦ ⟨hk ▸ k.isLt, hn⟩, fun ⟨hl, hn⟩ ↦ ⟨⟨⟨u.val, hl⟩, Fin.ext rfl⟩, hn⟩⟩
private theorem fLt_nd {N m : ℕ} (hm : m ≤ N) (f : Fin m → Fin N) : (fLt hm f).Nodup :=
  ((List.nodup_finRange m).map fun _ _ h ↦ by simpa [Fin.ext_iff] using h).filter _
private theorem fLt_snoc {N m : ℕ} (hm : m + 1 ≤ N) (f0 : Fin m → Fin N) (v0 : Fin N) :
    fLt hm (snoc f0 v0) = (fLt (le_of_lt hm) f0).filter (fun u ↦ decide (u ≠ v0)) ++
        if (⟨m, hm⟩ : Fin N) ≠ v0 ∧ (⟨m, hm⟩ : Fin N) ∉ imgF f0 then [⟨m, hm⟩] else [] := by
  have hmap : (List.finRange (m + 1)).map (castLE hm) =
      (List.finRange m).map (castLE (le_of_lt hm)) ++ [⟨m, hm⟩] := by
    refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
    simp only [List.getElem_append, List.length_map, List.length_finRange]; split_ifs with hlt
    · simp
    · have hi : i = m := by simp at h1; omega
      subst hi; simp
  rw [fLt, hmap, List.filter_append, fLt, List.filter_filter]; congr 1
  · exact List.filter_congr fun _ _ ↦ by simp [imgF_snoc]
  · by_cases h1 : (⟨m, hm⟩ : Fin N) = v0 <;> by_cases h2 : (⟨m, hm⟩ : Fin N) ∈ imgF f0 <;>
      simp [imgF_snoc, h1, h2] <;> simp_all
private theorem wTo_inj {N : ℕ} : ∀ (m : ℕ) (f : Fin m → Fin N), Function.Injective f →
    (∀ u : Fin N, u ∉ imgF f → m ≤ (wTo m f u).val ∧ (u.val < m → wTo m f u ∈ imgF f)) ∧
    (∀ u₁ u₂ : Fin N, u₁ ∉ imgF f → u₂ ∉ imgF f → wTo m f u₁ = wTo m f u₂ → u₁ = u₂) := by
  intro m; induction m with
  | zero => exact fun _ _ ↦ ⟨fun _ _ ↦ ⟨Nat.zero_le _, fun h ↦ absurd h (Nat.not_lt_zero _)⟩,
      fun _ _ _ _ h ↦ h⟩
  | succ m ih =>
    intro f hf; let f0 := init f; let v0 : Fin N := f (last m)
    obtain ⟨h1, h3⟩ := ih f0 fun _ _ hij ↦ castSucc_inj.mp (hf hij)
    have hf_snoc : f = snoc f0 v0 := (snoc_init_self f).symm
    have hv0_not : v0 ∉ imgF f0 := by
      simp only [imgF, mem_image, mem_univ, true_and, f0, init]
      rintro ⟨i, hi⟩; exact castSucc_ne_last i (hf hi)
    have him_eq : imgF f = insert v0 (imgF f0) := by rw [hf_snoc, imgF_snoc]
    have hv0_walk := h1 v0 hv0_not
    have hv0_im : wTo m f0 v0 ∈ imgF (snoc f0 v0) := by
      rw [← hf_snoc, him_eq, mem_insert]
      exact (lt_or_ge v0.val m).elim (fun h ↦ Or.inr (hv0_walk.2 h)) (fun h ↦ Or.inl (wTo_ge f0 h))
    refine ⟨fun u hu ↦ ?_, fun u₁ u₂ hu₁ hu₂ heq ↦ ?_⟩
    · rw [him_eq, mem_insert, not_or] at hu; obtain ⟨hne, hu0⟩ := hu
      have hu_w := h1 u hu0; rw [hf_snoc, wTo_snoc]
      by_cases hum : (wTo m f0 u).val = m
      · rw [ite_t hum]; refine ⟨?_, fun _ ↦ hv0_im⟩
        have hne_m : (wTo m f0 v0).val ≠ m := fun hv0m ↦
          hne (h3 u v0 hu0 hv0_not (Fin.ext (hum.trans hv0m.symm)))
        have hv0_le := hv0_walk.1; omega
      · rw [ite_f hum]; refine ⟨by omega, fun hult ↦ ?_⟩
        rw [← hf_snoc, him_eq, mem_insert]
        exact Or.inr (hu_w.2 ((Nat.lt_succ_iff_lt_or_eq.mp hult).resolve_right fun heq ↦
          hum ((congrArg Fin.val (wTo_ge f0 (le_of_eq heq.symm))).trans heq)))
    · rw [him_eq, mem_insert, not_or] at hu₁ hu₂; rw [hf_snoc, wTo_snoc, wTo_snoc] at heq
      by_cases hw1 : (wTo m f0 u₁).val = m <;> by_cases hw2 : (wTo m f0 u₂).val = m
      · exact h3 u₁ u₂ hu₁.2 hu₂.2 (Fin.ext (hw1.trans hw2.symm))
      · rw [ite_t hw1, ite_f hw2] at heq
        exact absurd (h3 v0 u₂ hv0_not hu₂.2 heq) (Ne.symm hu₂.1)
      · rw [ite_f hw1, ite_t hw2] at heq; exact absurd (h3 u₁ v0 hu₁.2 hv0_not heq) hu₁.1
      · rw [ite_f hw1, ite_f hw2] at heq; exact h3 u₁ u₂ hu₁.2 hu₂.2 heq
private theorem wTo_inv {N : ℕ} (m : ℕ) (hm : m ≤ N) (f : PDP N m) :
    (∀ u : Fin N, u ∉ imgF f.1 → m ≤ (wTo m f.1 u).val ∧ (u.val < m → wTo m f.1 u ∈ imgF f.1)) ∧
    (∀ v ∈ imgF f.1, m ≤ v.val → ∃ u ∈ fLt hm f.1, wTo m f.1 u = v) ∧
    (∀ u₁ u₂ : Fin N, u₁ ∉ imgF f.1 → u₂ ∉ imgF f.1 → wTo m f.1 u₁ = wTo m f.1 u₂ → u₁ = u₂) := by
  obtain ⟨h1, h3⟩ := wTo_inj m f.1 f.2.1; refine ⟨h1, fun v hv hvm ↦ ?_, h3⟩
  let L := (fLt hm f.1).toFinset; let B := (imgF f.1).filter fun z : Fin N ↦ m ≤ z.val
  let A := (imgF f.1).filter fun z : Fin N ↦ z.val < m
  let U := Finset.univ.filter fun z : Fin N ↦ z.val < m
  have hUc : U.card = m := (card_bij (fun (i : Fin m) _ ↦ castLE hm i)
    (fun i _ ↦ mem_filter.mpr ⟨mem_univ _, i.isLt⟩) (fun _ _ _ _ h ↦ castLE_inj.mp h)
    fun z hz ↦ ⟨⟨z.val, (mem_filter.mp hz).2⟩, mem_univ _, Fin.ext rfl⟩).symm.trans (card_fin m)
  have hUP : A ∪ L = U := by
    ext z; simp only [A, L, U, mem_union, mem_filter, mem_univ, true_and, List.mem_toFinset,
      mem_fLt hm]; tauto
  have hAL : Disjoint A L := disjoint_left.mpr fun z hA hL ↦ by
    simp only [A, L, mem_filter, List.mem_toFinset, mem_fLt hm] at hA hL; exact hL.2 hA.1
  have hAB : A ∪ B = imgF f.1 := by
    ext z; simp only [A, B, mem_union, mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun h ↦ (lt_or_ge z.val m).elim (fun hlt ↦ Or.inl ⟨h, hlt⟩) (fun hge ↦ Or.inr ⟨h, hge⟩)⟩
  have hABd : Disjoint A B := disjoint_left.mpr fun z hA hB ↦ by
    simp only [A, B, mem_filter] at hA hB; omega
  have hLB : L.card = B.card := by
    have h1c := card_union_of_disjoint hAL; rw [hUP, hUc] at h1c
    have h2c := card_union_of_disjoint hABd
    rw [hAB, imgF, card_image_of_injective _ f.2.1, card_fin] at h2c; omega
  have hsub : L.image (wTo m f.1) ⊆ B := fun z hz ↦ by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
    obtain ⟨hl, hn⟩ := (mem_fLt hm).mp (List.mem_toFinset.mp hu)
    exact mem_filter.mpr ⟨(h1 u hn).2 hl, (h1 u hn).1⟩
  have him : L.image (wTo m f.1) = B := eq_of_subset_of_card_le hsub (by
    rw [card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq ↦ h3 u₁ u₂
      ((mem_fLt hm).mp (List.mem_toFinset.mp hu₁)).2
      ((mem_fLt hm).mp (List.mem_toFinset.mp hu₂)).2 heq, hLB])
  have hmem : v ∈ L.image (wTo m f.1) := him.symm ▸ mem_filter.mpr ⟨hv, hvm⟩
  obtain ⟨u, hu, huw⟩ := mem_image.mp hmem
  exact ⟨u, List.mem_toFinset.mp hu, huw⟩
private theorem repA_spec {xs : List ℕ} (hnd : xs.Nodup) (i val : ℕ) : repA i val xs =
    if i ∈ xs then xs.map (fun x ↦ if x = i then val else x) else xs ++ [val] := by
  induction xs with
  | nil => simp [repA]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd; dsimp [repA]; cases hxi : (x == i)
    · have hne : x ≠ i := fun h ↦ by simp [h] at hxi
      by_cases hi : i ∈ xs <;> simp [ih hnd.2, hi, hne, hne.symm]
    · have heq : x = i := beq_iff_eq.mp hxi; subst heq
      have hmap : xs.map (fun y ↦ if y = x then val else y) = xs :=
        (List.map_congr_left fun y hy ↦ ite_f fun h ↦ absurd (h ▸ hy) hnd.1).trans (List.map_id _)
      simp [hmap]
private theorem mem_eOf {N m : ℕ} (hm : m ≤ N) (f : PDP N m) (v : Fin N) :
    v.val ∈ eOf hm f.1 ↔ v ∈ imgF f.1 ∧ m ≤ v.val := by
  obtain ⟨h1, h2, _⟩ := wTo_inv m hm f; rw [eOf, List.mem_map]
  refine ⟨fun ⟨u, hu, heq⟩ ↦ ?_, fun ⟨hv, hvm⟩ ↦ ?_⟩
  · obtain ⟨hl, hn⟩ := (mem_fLt hm).mp hu; have hwv : wTo m f.1 u = v := Fin.ext heq
    exact ⟨hwv ▸ (h1 u hn).2 hl, hwv ▸ (h1 u hn).1⟩
  · obtain ⟨u, hu, huw⟩ := h2 v hv hvm; exact ⟨u, hu, congrArg Fin.val huw⟩
private theorem eOf_empty {N m : ℕ} (hm : m ≤ N) (f : PDP N m) :
    (eOf hm f.1).isEmpty = true ↔ ∀ i : Fin m, (f.1 i).val < m := by
  rw [List.isEmpty_iff]; refine ⟨fun hemp i ↦ by_contra fun hge ↦ ?_,
    fun hall ↦ List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ ?_⟩
  · have hmem := (mem_eOf hm f (f.1 i)).mpr ⟨mem_image_of_mem f.1 (mem_univ i), not_lt.mp hge⟩
    rw [hemp] at hmem; cases hmem
  · obtain ⟨u, hu, -⟩ := List.mem_map.mp hx; obtain ⟨hl, hn⟩ := (mem_fLt hm).mp hu
    have hw := (wTo_inv m hm f).1 u hn; obtain ⟨i, -, hi⟩ := mem_image.mp (hw.2 hl)
    exact absurd (hall i) (not_lt.mpr (hi ▸ hw.1))
private theorem eOf_snoc {N m : ℕ} (hm : m + 1 ≤ N) (f0 : PDP N m) {v0 : Fin N}
    (hv0_not : v0 ∉ imgF f0.1) : let rem := ((fLt (le_of_lt hm) f0.1).filter
      (fun u ↦ decide (u ≠ v0))).map fun u ↦ (wTo m f0.1 u).val
    eOf hm (snoc f0.1 v0) =
      if (wTo m f0.1 v0).val = m then rem else repA m (wTo m f0.1 v0).val rem := by
  intro rem; have hm0 : m ≤ N := le_of_lt hm; obtain ⟨h1, h2, h3⟩ := wTo_inv m hm0 f0
  let ls := (fLt hm0 f0.1).filter (fun u ↦ decide (u ≠ v0))
  have hls_sub : ∀ u ∈ ls, u ∈ fLt hm0 f0.1 := fun _ h ↦ List.mem_of_mem_filter h
  have hwalk_eq : eOf hm (snoc f0.1 v0) = (ls.map fun u ↦
        if (wTo m f0.1 u).val = m then (wTo m f0.1 v0).val else (wTo m f0.1 u).val) ++
      if (⟨m, hm⟩ : Fin N) ≠ v0 ∧ (⟨m, hm⟩ : Fin N) ∉ imgF f0.1 then
        [(wTo m f0.1 v0).val] else [] := by
    rw [eOf, fLt_snoc hm f0.1 v0, List.map_append]; congr 1
    · exact List.map_congr_left fun u _ ↦ by simp only [wTo_snoc]; split_ifs <;> rfl
    · split_ifs <;> simp [wTo_snoc, wTo_ge f0.1 (x := ⟨m, hm⟩) le_rfl]
  rw [hwalk_eq]; by_cases hwv0 : (wTo m f0.1 v0).val = m
  · rw [ite_t hwv0]
    have hno_app : ¬ ((⟨m, hm⟩ : Fin N) ≠ v0 ∧ (⟨m, hm⟩ : Fin N) ∉ imgF f0.1) := by
      rintro ⟨hne, hni⟩; exact hne (h3 ⟨m, hm⟩ v0 hni hv0_not (Fin.ext
        ((congrArg Fin.val (wTo_ge f0.1 (x := ⟨m, hm⟩) le_rfl)).trans hwv0.symm)))
    rw [ite_f hno_app, List.append_nil]; refine List.map_congr_left fun u hu ↦ ?_
    have hu_f := hls_sub u hu; rw [List.mem_filter, decide_eq_true_eq] at hu
    have hwm : (wTo m f0.1 u).val ≠ m := fun heq ↦ hu.2
      (h3 u v0 ((mem_fLt hm0).mp hu_f).2 hv0_not (Fin.ext (heq.trans hwv0.symm)))
    simp [hwm]
  · rw [ite_f hwv0]
    have hrem_nd : rem.Nodup := (List.nodup_map_iff_inj_on ((fLt_nd hm0 f0.1).filter _)).mpr
      fun u1 hu1 u2 hu2 heq ↦ h3 u1 u2 ((mem_fLt hm0).mp (hls_sub u1 hu1)).2
        ((mem_fLt hm0).mp (hls_sub u2 hu2)).2 (Fin.ext heq)
    have hmem_m : m ∈ rem ↔ ∃ u ∈ ls, (wTo m f0.1 u).val = m := by dsimp [rem]; rw [List.mem_map]
    rw [repA_spec hrem_nd]; simp only [hmem_m]
    by_cases hm_im : (⟨m, hm⟩ : Fin N) ∈ imgF f0.1
    · obtain ⟨u0, hu0, hu0w⟩ := h2 ⟨m, hm⟩ hm_im le_rfl
      have hu0_ls : u0 ∈ ls := List.mem_filter.mpr ⟨hu0, decide_eq_true fun heq ↦
        hwv0 (heq ▸ congrArg Fin.val hu0w)⟩
      rw [ite_f fun ⟨_, h⟩ ↦ h hm_im, List.append_nil,
        ite_t ⟨u0, hu0_ls, congrArg Fin.val hu0w⟩, List.map_map]; rfl
    · have hno : ¬ ∃ u ∈ ls, (wTo m f0.1 u).val = m := fun ⟨u, hu, heq⟩ ↦ by
        have huf := (mem_fLt hm0).mp (hls_sub u hu)
        have hwm : wTo m f0.1 u = wTo m f0.1 ⟨m, hm⟩ := by
          rw [wTo_ge f0.1 (x := ⟨m, hm⟩) le_rfl]; exact Fin.ext heq
        have hlt := huf.1; rw [h3 u ⟨m, hm⟩ huf.2 hm_im hwm] at hlt; exact lt_irrefl m hlt
      have hne_m : (⟨m, hm⟩ : Fin N) ≠ v0 := fun heq ↦
        hwv0 (by rw [← heq, wTo_ge f0.1 le_rfl])
      rw [ite_t ⟨hne_m, hm_im⟩, ite_f hno]; congr 1
      exact List.map_congr_left fun u hu ↦ by
        simp [show (wTo m f0.1 u).val ≠ m from fun heq ↦ hno ⟨u, hu, heq⟩]
private theorem stats_snoc {N m : ℕ} (f0 : Fin m → Fin N) (v0 : Fin N) :
    let f := snoc f0 v0
    pAC f = pAC f0 + (if pArec f (last m) then 1 else 0) ∧
    pEC f = pEC f0 + (if pRec f (last m) ∧ ¬ pArec f (last m) then 1 else 0) ∧
    pCC f = pCC f0 + (if (wTo m f0 v0).val = m then 1 else 0) := by
  intro f
  have hrec_cs : ∀ i : Fin m, pRec f i.castSucc ↔ pRec f0 i := fun i ↦ by
    refine ⟨fun h j hj ↦ by simpa [f] using h j.castSucc (castSucc_lt_castSucc_iff.mpr hj),
      fun h j hj ↦ ?_⟩
    rcases eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
    · simpa [f] using h k (castSucc_lt_castSucc_iff.mp hj)
    · exact absurd hj (not_lt.mpr (le_last _))
  have harec_cs : ∀ i : Fin m, pArec f i.castSucc ↔ pArec f0 i := fun i ↦ by
    refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
    · simpa [f] using h w fun j hj ↦ by
        rcases eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
        · simpa [f] using hw k (castSucc_le_castSucc_iff.mp hj)
        · exact absurd hj (not_le.mpr (castSucc_lt_last i))
    · simpa [f] using h w fun k hk ↦ by
        simpa [f] using hw k.castSucc (castSucc_le_castSucc_iff.mp hk)
  have hsplit : ∀ (P : Fin (m + 1) → Prop) [DecidablePred P], (Finset.univ.filter P).card =
      (Finset.univ.filter fun i : Fin m ↦ P i.castSucc).card + if P (last m) then 1 else 0 :=
    fun P _ ↦ by
      rw [univ_castSuccEmb, Finset.cons_eq_insert, Finset.filter_insert, Finset.filter_map]
      split_ifs
      · rw [card_insert_of_notMem (by simp), Finset.card_map]; rfl
      · rw [Finset.card_map]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [pAC, hsplit, pAC]; congr 2; ext i; simp [harec_cs]
  · rw [pEC, hsplit, pEC]; congr 2; ext i; simp [hrec_cs, harec_cs]
  · rw [pCC, hsplit, pCC]
    have hpt : ∀ i : Fin m, (wTo i.castSucc.val (pRes f i.castSucc.val (le_of_lt i.castSucc.isLt))
        (f i.castSucc)).val = i.castSucc.val ↔
        (wTo i.val (pRes f0 i.val (le_of_lt i.isLt)) (f0 i)).val = i.val := fun i ↦ by
      have hp_eq : pRes f i.castSucc.val (le_of_lt i.castSucc.isLt) =
          pRes f0 i.val (le_of_lt i.isLt) := funext fun j ↦ by
        dsimp only [pRes, f]
        rw [show (⟨j.val, lt_of_lt_of_le j.isLt (le_of_lt i.castSucc.isLt)⟩ : Fin (m + 1)) =
          (⟨j.val, lt_of_lt_of_le j.isLt (le_of_lt i.isLt)⟩ : Fin m).castSucc from rfl,
          snoc_castSucc]
      rw [hp_eq]; dsimp only [f]; rw [snoc_castSucc]; rfl
    have hlast : (wTo (last m).val (pRes f (last m).val (le_of_lt (last m).isLt))
        (f (last m))).val = (last m).val ↔ (wTo m f0 v0).val = m := by
      have hp_eq : pRes f (last m).val (le_of_lt (last m).isLt) = f0 := funext fun j ↦ by
        dsimp only [pRes, f]; rw [show (⟨j.val, lt_of_lt_of_le j.isLt
          (le_of_lt (last m).isLt)⟩ : Fin (m + 1)) = j.castSucc from rfl, snoc_castSucc]
      rw [hp_eq]; dsimp only [f]; rw [snoc_last]; rfl
    simp only [hlast]; congr 2; exact Finset.filter_congr fun i _ ↦ hpt i

private theorem img_Iio_iff {N m : ℕ} (hm : m < N) (f0 : PDP N m) :
    (Finset.Iio (⟨m, hm⟩ : Fin N) ⊆ imgF f0.1) ↔ ∀ i : Fin m, (f0.1 i).val < m := by
  have hc : (imgF f0.1).card = (Finset.Iio (⟨m, hm⟩ : Fin N)).card := by
    rw [imgF, card_image_of_injective _ f0.2.1, card_fin, card_Iio]
  refine ⟨fun h i ↦ lt_def.mp (mem_Iio.mp (by
      rw [eq_of_subset_of_card_le h hc.le]; exact mem_image_of_mem _ (mem_univ i))),
    fun hall z hz ↦ ?_⟩
  have hsub : imgF f0.1 ⊆ Finset.Iio (⟨m, hm⟩ : Fin N) := fun _ hw ↦ by
    obtain ⟨i, -, rfl⟩ := mem_image.mp hw; exact mem_Iio.mpr (hall i)
  rw [eq_of_subset_of_card_le hsub hc.ge]; exact hz
private theorem pRec_even {N m : ℕ} (hm : m + 1 ≤ N) (f0 : PDP N m) {v0 : Fin N}
    (hv0_ge : m ≤ v0.val) : let ends := eOf (le_of_lt hm) f0.1
    let mx1 := if ends.isEmpty then 0 else mxL ends + 1
    pRec (snoc f0.1 v0) (last m) ↔ mx1.ble v0.val = true := by
  intro ends mx1; have hm0 : m ≤ N := le_of_lt hm
  have hble : ∀ a b : ℕ, a.ble b = true ↔ a ≤ b := fun a b ↦ by simp [Nat.ble_eq]
  by_cases hemp : ends.isEmpty = true
  · have hall := (eOf_empty hm0 f0).mp hemp
    rw [show mx1 = 0 from by simp [mx1, hemp], hble]; simp only [Nat.zero_le, iff_true, pRec]
    intro j hj; obtain ⟨k, rfl⟩ := eq_castSucc_of_ne_last (ne_of_lt hj)
    simpa using lt_def.mpr (lt_of_lt_of_le (hall k) hv0_ge)
  · have hns : ends ≠ [] := fun h ↦ hemp (by simp [h])
    have hmx1 : mx1 = ends.foldr max 0 + 1 := by dsimp [mx1]; rw [ite_f (by simp [hemp])]; rfl
    have hfl : ∀ ls : List ℕ, ls ≠ [] → (ls.foldr max 0 < v0.val ↔ ∀ k ∈ ls, k < v0.val) :=
      fun ls hls ↦ by induction ls with
      | nil => exact absurd rfl hls
      | cons a ls ih => cases ls with
        | nil => simp | cons b bs =>
          rw [List.foldr_cons, max_lt_iff, ih (List.cons_ne_nil b bs)]; simp
    rw [hmx1, hble, Nat.succ_le_iff, hfl _ hns]; simp only [pRec, ends, eOf, List.mem_map]
    refine ⟨fun hrec _ ⟨u, hu, heq⟩ ↦ ?_, fun hall j hj ↦ ?_⟩
    · subst heq; obtain ⟨hl, hn⟩ := (mem_fLt hm0).mp hu
      obtain ⟨i, -, hi⟩ := mem_image.mp (((wTo_inv m hm0 f0).1 u hn).2 hl)
      simpa [← hi] using lt_def.mp (hrec i.castSucc (castSucc_lt_last i))
    · obtain ⟨i, rfl⟩ := eq_castSucc_of_ne_last (ne_of_lt hj)
      simp only [snoc_castSucc, snoc_last]; rcases lt_or_ge (f0.1 i).val m with hlt | hge
      · exact lt_def.mpr (lt_of_lt_of_le hlt hv0_ge)
      · obtain ⟨u, hu, huw⟩ := (wTo_inv m hm0 f0).2.1 (f0.1 i)
          (mem_image_of_mem _ (mem_univ _)) hge
        exact lt_def.mpr (by simpa [huw] using hall (wTo m f0.1 u).val ⟨u, hu, rfl⟩)
private theorem pArec_all {N m : ℕ} (f0 : PDP N m) (v0 : Fin N) :
    pArec (snoc f0.1 v0) (last m) ↔ ∀ w : Fin N, w ≠ v0 → w ∉ imgF f0.1 → v0 < w := by
  have him := imgF_snoc f0.1 v0
  refine ⟨fun h w hne hni ↦ (by simpa [snoc_last] using h w fun j _ hj ↦ (by
      have hm : w ∈ imgF (snoc f0.1 v0) := mem_image.mpr ⟨j, mem_univ _, hj⟩
      rw [him, mem_insert] at hm; exact hm.elim hne hni)),
    fun h w hw ↦ (by
      simp only [snoc_last]
      refine h w (fun heq ↦ (by have hw' := hw (last m) le_rfl; simp [heq] at hw')) fun hm ↦ (by
        obtain ⟨i, -, hi⟩ := mem_image.mp hm
        have hw' := hw i.castSucc (le_last _); simp [hi] at hw'))⟩
private theorem pArec_ge {N m : ℕ} (hm : m + 1 ≤ N) (f0 : PDP N m) {v0 : Fin N}
    (hv0_ge : m ≤ v0.val) : pArec (snoc f0.1 v0) (last m) ↔
      (eOf (le_of_lt hm) f0.1).isEmpty = true ∧ v0.val = m := by
  rw [pArec_all, eOf_empty (le_of_lt hm) f0, ← img_Iio_iff hm f0]
  refine ⟨fun ha ↦ ?_, fun ⟨hsub, hv0_eq⟩ w hne hni ↦ ?_⟩
  · have hsub : Finset.Iio (⟨m, hm⟩ : Fin N) ⊆ imgF f0.1 := fun x hx ↦ by
      rw [mem_Iio, lt_def] at hx; by_contra hni
      have hlt := lt_def.mp (ha x (fun heq ↦ by subst heq; dsimp at hx; omega) hni)
      dsimp at hx; omega
    have hv0_eq : v0.val = m := by
      by_contra hne
      have hm_lt : (⟨m, hm⟩ : Fin N) < v0 := lt_def.mpr (lt_of_le_of_ne hv0_ge (Ne.symm hne))
      have hm_im : (⟨m, hm⟩ : Fin N) ∈ imgF f0.1 := by
        by_contra hni; exact lt_asymm hm_lt (ha ⟨m, hm⟩ (ne_of_lt hm_lt) hni)
      have hc := card_le_card (insert_subset_iff.mpr ⟨hm_im, hsub⟩)
      rw [card_insert_of_notMem (by simp), card_Iio, imgF,
        card_image_of_injective _ f0.2.1, card_fin] at hc; dsimp at hc; omega
    exact ⟨hsub, hv0_eq⟩
  · have hw_ge : m ≤ w.val := by_contra fun hlt ↦
      hni (hsub (mem_Iio.mpr (lt_def.mpr (not_le.mp hlt))))
    exact lt_def.mpr (by
      rw [hv0_eq]; exact lt_of_le_of_ne hw_ge fun heq ↦ hne (Fin.ext (hv0_eq.trans heq).symm))
private theorem pArec_even {N m : ℕ} (hm : m + 1 ≤ N) (f0 : PDP N m) {v0 : Fin N}
    (hv0_ge : m ≤ v0.val) : pArec (snoc f0.1 v0) (last m) ↔
      ((eOf (le_of_lt hm) f0.1).isEmpty && (v0.val == m)) = true := by
  rw [Bool.and_eq_true, beq_iff_eq, pArec_ge hm f0 hv0_ge]
private theorem not_pErec_odd {N m : ℕ} (f0 : PDP N m) {v0 : Fin N} (hv0_le : v0.val ≤ m) :
    ¬ (pRec (snoc f0.1 v0) (last m) ∧ ¬ pArec (snoc f0.1 v0) (last m)) := fun ⟨hrec, hnot⟩ ↦ by
  have hsub : imgF f0.1 ⊆ Finset.Iio v0 := fun _ hz ↦ by
    obtain ⟨i, -, rfl⟩ := mem_image.mp hz
    simpa using mem_Iio.mpr (hrec i.castSucc (castSucc_lt_last i))
  have hc := card_le_card hsub
  rw [imgF, card_image_of_injective _ f0.2.1, card_fin, card_Iio] at hc
  have hv0_eq : v0.val = m := by omega
  have heq_set := eq_of_subset_of_card_le hsub
    (by rw [imgF, card_image_of_injective _ f0.2.1, card_fin, card_Iio, hv0_eq])
  refine hnot ((pArec_all f0 v0).mpr fun w hne hni ↦ ?_)
  rw [heq_set, mem_Iio, not_lt] at hni; exact lt_of_le_of_ne hni hne.symm
private theorem pArec_odd {N m : ℕ} (hm : m + 1 ≤ N) (f0 : PDP N m) {v0 : Fin N}
    (hv0_not : v0 ∉ imgF f0.1) (hv0_le : v0.val ≤ m) : pArec (snoc f0.1 v0) (last m) ↔
      (if v0.val = m then (eOf (le_of_lt hm) f0.1).isEmpty = true
        else (fLt (le_of_lt hm) f0.1).head? = some v0) := by
  have hm0 : m ≤ N := le_of_lt hm; by_cases hv0_eq : v0.val = m
  · rw [ite_t hv0_eq, pArec_ge hm f0 (le_of_eq hv0_eq.symm), and_iff_left hv0_eq]
  · rw [ite_f hv0_eq, pArec_all]
    have hsorted : (fLt hm0 f0.1).Pairwise (· < ·) := by
      refine List.Pairwise.filter _ ?_; rw [List.pairwise_iff_getElem]
      intro i j _ _ hij; simp only [List.getElem_map, List.getElem_finRange]; exact lt_def.mpr hij
    have hv0_lt : v0.val < m := lt_of_le_of_ne hv0_le hv0_eq
    have hv0_mem : v0 ∈ fLt hm0 f0.1 := (mem_fLt hm0).mpr ⟨hv0_lt, hv0_not⟩
    cases hls : fLt hm0 f0.1 with
    | nil => rw [hls] at hv0_mem; cases hv0_mem
    | cons hd tl =>
      rw [hls] at hsorted hv0_mem; rw [List.pairwise_cons] at hsorted
      simp only [List.head?_cons, Option.some.injEq]; refine ⟨fun ha ↦ ?_, fun h w hne hni ↦ ?_⟩
      · rcases List.mem_cons.mp hv0_mem with rfl | htl
        · rfl
        · obtain ⟨_, hhd_not⟩ := (mem_fLt hm0).mp (hls ▸ List.mem_cons_self)
          exact absurd (ha hd (ne_of_lt (hsorted.1 v0 htl)) hhd_not)
            (not_lt.mpr (le_of_lt (hsorted.1 v0 htl)))
      · subst h; rcases lt_or_ge w.val m with hw_lt | hw_ge
        · rcases List.mem_cons.mp (hls ▸ (mem_fLt hm0).mpr ⟨hw_lt, hni⟩) with rfl | htl
          · exact absurd rfl hne
          · exact hsorted.1 w htl
        · exact lt_def.mpr (lt_of_lt_of_le hv0_lt hw_ge)
private abbrev Pred (N m : ℕ) (f0 : PDP N m) (v : Fin N) : Prop :=
  v ∉ imgF f0.1 ∧ (Even m → m ≤ v.val) ∧ (Odd m → v.val ≤ m)
private def snocP {N m : ℕ} (f0 : PDP N m) (v : Fin N) (h : Pred N m f0 v) : PDP N (m + 1) :=
  ⟨snoc f0.1 v, fun a b hab ↦ by
    rcases eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl <;>
      rcases eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
    · exact congrArg castSucc (f0.2.1 (by simpa using hab))
    · simp only [snoc_castSucc, snoc_last] at hab
      exact absurd (hab ▸ mem_image_of_mem f0.1 (mem_univ a')) h.1
    · simp only [snoc_castSucc, snoc_last] at hab
      exact absurd (hab.symm ▸ mem_image_of_mem f0.1 (mem_univ b')) h.1
    · rfl,
  fun i ↦ by rcases eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;>
    [simpa using f0.2.2 j; simpa using h.2]⟩
private theorem sum_PDP {R : Type*} [AddCommMonoid R] (N m : ℕ) (G : (Fin (m + 1) → Fin N) → R) :
    ∑ f : PDP N (m + 1), G f.1 =
      ∑ f0 : PDP N m, ∑ v : Fin N, if Pred N m f0 v then G (snoc f0.1 v) else 0 := by
  classical
  let e : PDP N (m + 1) ≃ (Σ f0 : PDP N m, {v : Fin N // Pred N m f0 v}) :=
    { toFun := fun f ↦ ⟨pInit f, ⟨f.1 (last m), pLast_nmem f, f.2.2 (last m)⟩⟩
      invFun := fun ⟨f0, ⟨v, hv⟩⟩ ↦ snocP f0 v hv
      left_inv := fun f ↦ Subtype.ext (snoc_init_self f.1)
      right_inv := fun ⟨f0, ⟨v, hv⟩⟩ ↦ Sigma.ext (Subtype.ext (by simp [pInit, snocP]))
        ((Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp; rw [show pInit (snocP f0 v hv) = f0 from
          Subtype.ext (by simp [pInit, snocP])])).mpr (by simp [snocP])) }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sigma]; refine sum_congr rfl fun f0 _ ↦ ?_
  change ∑ y : {v : Fin N // Pred N m f0 v}, G (snoc f0.1 y.1) = _
  rw [← sum_filter]
  exact Finset.sum_bij (fun y _ ↦ y.1) (fun y _ ↦ mem_filter.mpr ⟨mem_univ _, y.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, (mem_filter.mp hv).2⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
private def wP {R : Type*} [CommRing R] (x y lam : R) {N m : ℕ} (f : Fin m → Fin N) : R :=
  x ^ pAC f * y ^ pEC f * lam ^ pCC f
private def sTerm {R : Type*} [CommRing R] (x y lam : R) {N m : ℕ} (hm : m + 1 ≤ N)
    (f0 : PDP N m) (key : List ℕ) (v : Fin N) : R := let f := snoc f0.1 v
  if eOf hm f = key then (if pArec f (last m) then x else 1) *
    (if pRec f (last m) ∧ ¬ pArec f (last m) then y else 1) *
    (if (wTo m f0.1 v).val = m then lam else 1) else 0
private theorem wP_snoc {R : Type*} [CommRing R] (x y lam : R) {N m : ℕ} (f0 : Fin m → Fin N)
    (v0 : Fin N) : wP x y lam (snoc f0 v0) = (if pArec (snoc f0 v0) (last m) then x else 1) *
      (if pRec (snoc f0 v0) (last m) ∧ ¬ pArec (snoc f0 v0) (last m) then y else 1) *
      (if (wTo m f0 v0).val = m then lam else 1) * wP x y lam f0 := by
  obtain ⟨ha, he, hc⟩ := stats_snoc f0 v0; simp only [wP, ha, he, hc, pow_add]; split_ifs <;> ring
private theorem sum_ite {α R : Type*} [AddCommMonoid R] [Fintype α] [DecidableEq α] (ls : List α)
    (hnd : ls.Nodup) (g : α → R) : (ls.map g).sum = ∑ v : α, if v ∈ ls then g v else 0 := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    rw [List.nodup_cons] at hnd; rw [List.map_cons, List.sum_cons, ih hnd.2]
    symm; rw [← add_sum_erase Finset.univ _ (mem_univ a),
      ite_t (List.mem_cons_self (a := a) (l := ls))]
    congr 1; rw [← add_sum_erase Finset.univ _ (mem_univ a), ite_f hnd.1, zero_add]
    exact sum_congr rfl fun v hv ↦ by simp [(mem_erase.mp hv).1]
private theorem evTr_eq {R : Type*} [CommRing R] (x y lam : R) {N m : ℕ} (hm : m + 1 ≤ N)
    (f0 : PDP N m) (v : Fin N) (key : List ℕ) {ends' : List ℕ} {ba be bc : Bool}
    (hend : ends' = eOf hm (snoc f0.1 v)) (ha : ba = true ↔ pArec (snoc f0.1 v) (last m))
    (he : be = true ↔ pRec (snoc f0.1 v) (last m) ∧ ¬ pArec (snoc f0.1 v) (last m))
    (hc : bc = true ↔ (wTo m f0.1 v).val = m) :
    evTr x y lam key (ends', ba, be, bc) = sTerm x y lam hm f0 key v := by
  dsimp [evTr, sTerm]; rw [hend]
  by_cases hk : eOf hm (snoc f0.1 v) = key <;> simp [hk, ha, he, hc]
private theorem sEven_sum {R : Type*} [CommRing R] (x y lam : R) {N m : ℕ} (hm : m + 1 ≤ N)
    (heven : Even m) (f0 : PDP N m) (key : List ℕ) : let hm0 := le_of_lt hm
    let ends := eOf hm0 f0.1; let mx1 := if ends.isEmpty then 0 else mxL ends + 1
    ((sEven m mx1 ends (List.range' m (N - m))).map (evTr x y lam key)).sum =
      ∑ v : Fin N, if Pred N m f0 v then sTerm x y lam hm f0 key v else 0 := by
  intro hm0 ends mx1
  let term : Fin N → R := fun v ↦ if Pred N m f0 v then sTerm x y lam hm f0 key v else 0
  have haux : ∀ ls : List (Fin N), (∀ v ∈ ls, m ≤ v.val) →
      ((sEven m mx1 ends (ls.map Fin.val)).map (evTr x y lam key)).sum = (ls.map term).sum := by
    intro ls hge; induction ls with
    | nil => simp [sEven]
    | cons va ls ih =>
      have ham : m ≤ va.val := hge va List.mem_cons_self
      rw [List.map_cons, List.map_cons, List.sum_cons]; dsimp only [sEven]
      by_cases hmem : va ∈ imgF f0.1
      · have hc : hasN va.val ends = true :=
          (hasN_iff _ _).mpr ((mem_eOf hm0 f0 va).mpr ⟨hmem, ham⟩)
        rw [ite_t hc, ih fun v hv ↦ hge v (List.mem_cons_of_mem _ hv)]
        dsimp [term]; rw [ite_f fun hv ↦ hv.1 hmem, zero_add]
      · have hc : hasN va.val ends = false := Bool.eq_false_iff.mpr fun h ↦
          hmem ((mem_eOf hm0 f0 va).mp ((hasN_iff _ _).mp h)).1
        have hpva : Pred N m f0 va :=
          ⟨hmem, fun _ ↦ ham, fun ho ↦ absurd ho (Nat.not_odd_iff_even.mpr heven)⟩
        rw [ite_f (by simp [hc]), List.map_cons, List.sum_cons,
          ih fun v hv ↦ hge v (List.mem_cons_of_mem _ hv)]; congr 1
        have hfilt : (fLt hm0 f0.1).filter (fun u ↦ decide (u ≠ va)) = fLt hm0 f0.1 :=
          List.filter_eq_self.mpr fun u hu ↦ decide_eq_true fun heq ↦
            not_lt.mpr ham (heq ▸ ((mem_fLt hm0).mp hu).1)
        have hends : (if va.val == m then ends else repA m va.val ends) =
            eOf hm (snoc f0.1 va) := by
          rw [eOf_snoc hm f0 hmem, hfilt, wTo_ge f0.1 ham]; by_cases hqm : va.val = m
          · rw [ite_t (beq_iff_eq.mpr hqm), ite_t hqm]; rfl
          · rw [ite_f (fun h ↦ hqm (beq_iff_eq.mp h)), ite_f hqm]; rfl
        have harec_b := (pArec_even hm f0 ham).symm; have hrec_b := (pRec_even hm f0 ham).symm
        have herec_b : (mx1.ble va.val && !(ends.isEmpty && (va.val == m))) = true ↔
            pRec (snoc f0.1 va) (last m) ∧ ¬ pArec (snoc f0.1 va) (last m) := by
          rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ← hrec_b, ← harec_b]
        dsimp only [term]; rw [ite_t hpva]
        exact evTr_eq x y lam hm f0 va key hends harec_b herec_b
          (by rw [beq_iff_eq, wTo_ge f0.1 ham])
  let fins : List (Fin N) := (List.finRange (N - m)).map fun k ↦ ⟨m + k.val, by omega⟩
  have hf_map : List.range' m (N - m) = fins.map Fin.val :=
    List.ext_getElem (by simp [fins]) fun i h1 _ ↦ by simp [fins]
  have hf_nd : fins.Nodup := (List.nodup_finRange (N - m)).map
    (f := fun k : Fin (N - m) ↦ (⟨m + k.val, by omega⟩ : Fin N))
    fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)
  rw [hf_map, haux fins fun v hv ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; dsimp; omega,
    sum_ite fins hf_nd term]
  refine sum_congr rfl fun v _ ↦ ?_
  have hmem : v ∈ fins ↔ m ≤ v.val := by
    simp only [fins, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun ⟨k, hk⟩ ↦ by rw [← hk]; dsimp; omega,
      fun h ↦ ⟨⟨v.val - m, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩
  by_cases hp : Pred N m f0 v
  · simp [hmem.mpr (hp.2.1 heven), term, ite_t hp]
  · simp [term, ite_f hp]
private theorem sOdd_sum {R : Type*} [CommRing R] (x y lam : R) {N m : ℕ} (hm : m + 1 ≤ N)
    (hodd : Odd m) (f0 : PDP N m) (key : List ℕ) : let hm0 := le_of_lt hm
    let ends := eOf hm0 f0.1; ((sOdd m ends).map (evTr x y lam key)).sum =
      ∑ v : Fin N, if Pred N m f0 v then sTerm x y lam hm f0 key v else 0 := by
  intro hm0 ends; let evalN : Fin N → ℕ := fun u ↦ (wTo m f0.1 u).val
  have hterm : ∀ (u : Fin N) (_ : u ∈ fLt hm0 f0.1) (isFirst : Bool)
      (_ : isFirst = true ↔ (fLt hm0 f0.1).head? = some u) (rem : List ℕ)
      (_ : rem = ((fLt hm0 f0.1).filter (fun w ↦ decide (w ≠ u))).map evalN),
      evTr x y lam key (if evalN u == m then rem else repA m (evalN u) rem,
        isFirst, false, evalN u == m) = sTerm x y lam hm f0 key u := by
    intro u hu_mem isFirst hfirst rem hrem_eq; obtain ⟨hu_lt, hu_ni⟩ := (mem_fLt hm0).mp hu_mem
    have hends : (if evalN u == m then rem else repA m (evalN u) rem) = eOf hm (snoc f0.1 u) := by
      rw [eOf_snoc hm f0 hu_ni, ← hrem_eq]; by_cases hqm : (wTo m f0.1 u).val = m
      · rw [ite_t (beq_iff_eq.mpr hqm), ite_t hqm]
      · rw [ite_f (fun h ↦ hqm (beq_iff_eq.mp h)), ite_f hqm]
    have harec_b := pArec_odd hm f0 hu_ni (le_of_lt hu_lt); rw [ite_f (ne_of_lt hu_lt)] at harec_b
    exact evTr_eq x y lam hm f0 u key hends (by simp [← harec_b, hfirst])
      (by simp [not_pErec_odd f0 (le_of_lt hu_lt)]) (by simp [evalN])
  have hstrands : ∀ p s : List (Fin N), fLt hm0 f0.1 = p ++ s →
      ((sOddS m p.isEmpty (p.map evalN) (s.map evalN)).map (evTr x y lam key)).sum =
        (s.map (sTerm x y lam hm f0 key)).sum := by
    intro p s hsplit; induction s generalizing p with
    | nil => simp [sOddS]
    | cons u s' ih =>
      have hnd := fLt_nd hm0 f0.1; rw [hsplit] at hnd
      have hu_mem : u ∈ fLt hm0 f0.1 := hsplit ▸ List.mem_append_right p List.mem_cons_self
      have hu_not_p : u ∉ p := fun hup ↦ by
        rw [List.nodup_append] at hnd; exact hnd.2.2 u hup u List.mem_cons_self rfl
      have hu_not_s' : u ∉ s' := by rw [List.nodup_append, List.nodup_cons] at hnd; exact hnd.2.1.1
      rw [List.map_cons, List.map_cons, List.sum_cons, sOddS, List.map_cons, List.sum_cons]
      have hih := ih (p ++ [u]) (by simpa [List.append_assoc] using hsplit)
      have hfalse : (p ++ [u]).isEmpty = false := by simp
      rw [List.map_append, List.map_singleton, hfalse] at hih; rw [hih]; congr 1
      have hrem_eq : p.map evalN ++ s'.map evalN =
          ((fLt hm0 f0.1).filter (fun w ↦ decide (w ≠ u))).map evalN := by
        rw [← List.map_append]; congr 1; rw [hsplit, List.filter_append]
        have hf1 : p.filter (fun w ↦ decide (w ≠ u)) = p :=
          List.filter_eq_self.mpr fun w hw ↦ decide_eq_true fun h ↦ hu_not_p (h ▸ hw)
        have hf2 : (u :: s').filter (fun w ↦ decide (w ≠ u)) = s' := by
          simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
            ↓reduceIte]
          exact List.filter_eq_self.mpr fun w hw ↦ decide_eq_true fun h ↦ hu_not_s' (h ▸ hw)
        rw [hf1, hf2]
      have hfirst : p.isEmpty = true ↔ (fLt hm0 f0.1).head? = some u := by
        rw [hsplit]; cases p with
        | nil => simp
        | cons a _ =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, List.cons_append, List.head?_cons,
            Option.some.injEq, false_iff]; intro h; subst h; exact hu_not_p List.mem_cons_self
      exact hterm u hu_mem p.isEmpty hfirst _ hrem_eq
  let vm : Fin N := ⟨m, hm⟩; have hs1 := hstrands [] (fLt hm0 f0.1) rfl
  simp only [List.isEmpty_nil, List.map_nil,
    sum_ite _ (fLt_nd hm0 f0.1) (sTerm x y lam hm f0 key)] at hs1
  rw [← add_sum_erase Finset.univ _ (mem_univ vm)]
  have hsum_rest : ∑ v ∈ Finset.univ.erase vm,
        (if Pred N m f0 v then sTerm x y lam hm f0 key v else 0) =
      ((sOddS m true [] ends).map (evTr x y lam key)).sum := by
    rw [show ends = (fLt hm0 f0.1).map evalN from rfl, hs1,
      ← add_sum_erase Finset.univ _ (mem_univ vm),
      ite_f fun h ↦ by have hlt := ((mem_fLt hm0).mp h).1; dsimp [vm] at hlt; omega, zero_add]
    refine sum_congr rfl fun v hv ↦ ?_; have hne : v ≠ vm := (mem_erase.mp hv).1
    have hmff : v ∈ fLt hm0 f0.1 ↔ Pred N m f0 v := by
      rw [mem_fLt hm0]
      exact ⟨fun ⟨hl, hn⟩ ↦ ⟨hn, fun he ↦ absurd hodd (Nat.not_odd_iff_even.mpr he),
          fun _ ↦ le_of_lt hl⟩,
        fun ⟨hn, _, hle⟩ ↦ ⟨lt_of_le_of_ne (hle hodd) fun h ↦ hne (Fin.ext h), hn⟩⟩
    simp [hmff]
  rw [hsum_rest]; dsimp [sOdd]; by_cases hcont : hasN m ends = true
  · have hmem_im : vm ∈ imgF f0.1 := ((mem_eOf hm0 f0 vm).mp ((hasN_iff _ _).mp hcont)).1
    rw [ite_t hcont, ite_f fun hp ↦ hp.1 hmem_im, zero_add]
  · have hm_not_im : vm ∉ imgF f0.1 := fun him ↦
      hcont ((hasN_iff _ _).mpr ((mem_eOf hm0 f0 vm).mpr ⟨him, le_rfl⟩))
    have hpvm : Pred N m f0 vm :=
      ⟨hm_not_im, fun he ↦ absurd hodd (Nat.not_odd_iff_even.mpr he), fun _ ↦ le_rfl⟩
    rw [ite_f (by simp [hcont]), ite_t hpvm, List.map_cons, List.sum_cons]; congr 1
    have hfilt : (fLt hm0 f0.1).filter (fun u ↦ decide (u ≠ vm)) = fLt hm0 f0.1 :=
      List.filter_eq_self.mpr fun u hu ↦ decide_eq_true fun heq ↦ by
        have hlt := ((mem_fLt hm0).mp hu).1; rw [heq] at hlt; simp [vm] at hlt
    have hcyc_val : (wTo m f0.1 vm).val = m := congrArg Fin.val (wTo_ge f0.1 le_rfl)
    have hends : ends = eOf hm (snoc f0.1 vm) := by
      rw [eOf_snoc hm f0 hm_not_im, hfilt, hcyc_val, ite_t rfl]; rfl
    have harec_b := pArec_odd hm f0 hm_not_im (le_rfl : vm.val ≤ m)
    dsimp [vm] at harec_b; rw [ite_t rfl] at harec_b
    exact evTr_eq x y lam hm f0 vm key hends harec_b.symm
      (by simp [not_pErec_odd f0 (le_rfl : vm.val ≤ m)]) (by simp [hcyc_val])
private theorem sum_evK {R : Type*} [CommRing R] (x y lam : R) (sts : List (List ℕ × G3D))
    (F : List ℕ → R) (K : Finset (List ℕ)) (hsub : ∀ p ∈ sts, p.1 ∈ K) :
    (sts.map fun p ↦ F p.1 * evG x y lam p.2).sum = ∑ k ∈ K, F k * evK x y lam k sts := by
  induction sts with
  | nil => simp [evK]
  | cons p sts ih =>
    rw [List.map_cons, List.sum_cons, ih fun q hq ↦ hsub q (List.mem_cons_of_mem _ hq)]
    simp only [evK, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq, hsub p List.mem_cons_self, ↓reduceIte]
private theorem dpL_spec {R : Type*} [CommRing R] (x y lam : R) (N D : ℕ) :
    ∀ (k m : ℕ) (_ : m + k = N) (sts : List (List ℕ × G3D)),
      (∀ key : List ℕ, evK x y lam key sts = ∑ f : PDP N m,
        if eOf (by omega : m ≤ N) f.1 = key then wP x y lam f.1 else 0) →
      ∀ key : List ℕ, evK x y lam key (dpL D m (decide (Even m)) (List.range' m k) sts) =
        ∑ f : PDP N N, if eOf le_rfl f.1 = key then wP x y lam f.1 else 0 := by
  intro k; induction k with
  | zero => intro m hk sts hinv key; subst hk; simpa [dpL] using hinv key
  | succ k ih =>
    intro m hk sts hinv key
    have hm0 : m ≤ N := by omega
    have hm1 : m + 1 ≤ N := by omega
    rw [List.range'_succ, dpL]
    have heq_not : (!decide (Even m)) = decide (Even (m + 1)) := by
      rcases Nat.even_or_odd m with he | ho
      · simp [he, Nat.not_even_iff_odd.mpr he.add_one]
      · simp [Nat.not_even_iff_odd.mpr ho, ho.add_odd odd_one]
    rw [heq_not]; refine ih (m + 1) (by omega) _ (fun key' ↦ ?_) key; rw [evK_tMrg, List.map_map]
    let stepFn : List ℕ → R := fun ends ↦ ((if decide (Even m) then
        sEven m (if ends.isEmpty then 0 else mxL ends + 1) ends (m :: List.range' (m + 1) k)
      else sOdd m ends).map (evTr x y lam key')).sum
    have hmap_fn : (sts.map (evK x y lam key' ∘ fun p ↦ tMrg 4
          ((if decide (Even m) then sEven m (if p.1.isEmpty then 0 else mxL p.1 + 1) p.1
              (m :: List.range' (m + 1) k) else sOdd m p.1).map fun t ↦
            [(t.1, shG t.2.1 t.2.2.1 t.2.2.2 p.2)]))).sum =
        (sts.map fun p ↦ stepFn p.1 * evG x y lam p.2).sum := by
      congr 1; refine List.map_congr_left fun p _ ↦ ?_
      dsimp only [Function.comp_apply]; rw [evK_tMrg, List.map_map]; exact evK_sh x y lam key' p.2 _
    rw [hmap_fn]; classical
    let K : Finset (List ℕ) :=
      (sts.map Prod.fst).toFinset ∪ Finset.univ.image fun f0 : PDP N m ↦ eOf hm0 f0.1
    rw [sum_evK x y lam sts stepFn K fun p hp ↦
      mem_union.mpr (Or.inl (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)))]
    simp_rw [hinv, mul_sum]; rw [sum_comm]
    have hmemK : ∀ f0 : PDP N m, eOf hm0 f0.1 ∈ K :=
      fun f0 ↦ mem_union.mpr (Or.inr (mem_image_of_mem _ (mem_univ _)))
    have hswap : ∑ f0 : PDP N m, ∑ k' ∈ K,
          stepFn k' * (if eOf hm0 f0.1 = k' then wP x y lam f0.1 else 0) =
        ∑ f0 : PDP N m, stepFn (eOf hm0 f0.1) * wP x y lam f0.1 := sum_congr rfl fun f0 _ ↦ by
      rw [sum_eq_single (eOf hm0 f0.1)
        (fun _ _ hne ↦ by rw [ite_f hne.symm, mul_zero]) (fun h ↦ absurd (hmemK f0) h), ite_t rfl]
    rw [hswap, eq_comm, sum_PDP N m (fun g ↦ if eOf hm1 g = key' then wP x y lam g else 0)]
    refine sum_congr rfl fun f0 _ ↦ ?_
    have hsf : stepFn (eOf hm0 f0.1) =
        ∑ v : Fin N, if Pred N m f0 v then sTerm x y lam hm1 f0 key' v else 0 := by
      have hrf : m :: List.range' (m + 1) k = List.range' m (N - m) := by
        rw [← List.range'_succ, show k + 1 = N - m by omega]
      dsimp [stepFn]; rw [hrf]; rcases Nat.even_or_odd m with he | ho
      · rw [ite_t (decide_eq_true he)]; exact sEven_sum x y lam hm1 he f0 key'
      · rw [ite_f fun h ↦ Nat.not_even_iff_odd.mpr ho (decide_eq_true_eq.mp h)]
        exact sOdd_sum x y lam hm1 ho f0 key'
    rw [hsf, sum_mul]; symm; refine sum_congr rfl fun v _ ↦ ?_
    by_cases hp : Pred N m f0 v
    · rw [ite_t hp, ite_t hp]; dsimp [sTerm]; rw [wP_snoc]; split_ifs <;> simp
    · rw [ite_f hp, ite_f hp, zero_mul]
private theorem pow_iter {N : ℕ} (σ : Perm (Fin N)) {k : ℕ} {x : Fin N} (h : (σ ^ k) x = x)
    (q : ℕ) : ((σ ^ k) ^ q) x = x := by
  induction q with | zero => rfl | succ q ih => rw [pow_succ', Perm.mul_apply, ih, h]
private theorem wTo_res {N : ℕ} (σ : Perm (Fin N)) :
    ∀ (m : ℕ) (hm : m ≤ N) (x : Fin N), x ∉ imgF (pRes σ m hm) →
      ∃ k : ℕ, (σ ^ k) x = wTo m (pRes σ m hm) x ∧
        m ≤ (wTo m (pRes σ m hm) x).val ∧ ∀ j < k, ((σ ^ j) x).val < m := by
  intro m; induction m with
  | zero => exact fun _ x _ ↦ ⟨0, rfl, Nat.zero_le _, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm x hx; have hm0 : m ≤ N := Nat.le_of_lt hm
    have hx0 : x ∉ imgF (pRes σ m hm0) := fun h ↦ by
      obtain ⟨i, -, rfl⟩ := mem_image.mp h
      exact hx (mem_image.mpr ⟨i.castSucc, mem_univ _, rfl⟩)
    have hx_ne : x ≠ σ ⟨m, hm⟩ :=
      fun h ↦ hx (mem_image.mpr ⟨last m, mem_univ _, h.symm⟩)
    obtain ⟨k0, hk0_eq, hk0_ge, hk0_lt⟩ := ih hm0 x hx0
    have hinit : init (pRes σ (m + 1) hm) = pRes σ m hm0 := rfl
    have hlast : pRes σ (m + 1) hm (last m) = σ ⟨m, hm⟩ := rfl
    rw [wTo, hinit, hlast]; by_cases hym : (wTo m (pRes σ m hm0) x).val = m
    · rw [ite_t hym]
      have hsm_not : σ ⟨m, hm⟩ ∉ imgF (pRes σ m hm0) := fun h ↦ by
        obtain ⟨i, -, hi⟩ := mem_image.mp h
        have hv := congrArg Fin.val (σ.injective hi); dsimp [pRes] at hv; omega
      obtain ⟨k1, hk1_eq, hk1_ge, hk1_lt⟩ := ih hm0 (σ ⟨m, hm⟩) hsm_not
      have hy_fin : wTo m (pRes σ m hm0) x = ⟨m, hm⟩ := Fin.ext hym
      have hz_eq : (σ ^ (k0 + 1 + k1)) x = wTo m (pRes σ m hm0) (σ ⟨m, hm⟩) := by
        rw [show k0 + 1 + k1 = k1 + (1 + k0) by omega, pow_add, Perm.mul_apply, pow_add, pow_one,
          Perm.mul_apply, hk0_eq, hy_fin, hk1_eq]
      have hp_inj : Function.Injective (pRes σ m hm0) := fun _ _ h ↦
        Fin.ext (by simpa [pRes] using σ.injective h)
      have hz_ne_m : (wTo m (pRes σ m hm0) (σ ⟨m, hm⟩)).val ≠ m := fun hzm ↦ hx_ne
        ((wTo_inj m (pRes σ m hm0) hp_inj).2 (σ ⟨m, hm⟩) x hsm_not hx0
          (Fin.ext (hzm.trans hym.symm))).symm
      refine ⟨k0 + 1 + k1, hz_eq, by omega, fun j hj ↦ ?_⟩
      rcases lt_or_ge j k0 with hjk0 | hjge
      · exact Nat.lt_succ_of_lt (hk0_lt j hjk0)
      · rcases eq_or_lt_of_le hjge with rfl | hjgt
        · rw [hk0_eq, hym]; exact Nat.lt_succ_self m
        · rw [show j = (j - (k0 + 1)) + (1 + k0) by omega, pow_add, Perm.mul_apply, pow_add,
            pow_one, Perm.mul_apply, hk0_eq, hy_fin]; exact Nat.lt_succ_of_lt (hk1_lt _ (by omega))
    · rw [ite_f hym]; exact ⟨k0, hk0_eq, by omega, fun j hj ↦ Nat.lt_succ_of_lt (hk0_lt j hj)⟩
private theorem pCC_eq {N : ℕ} (σ : Perm (Fin N)) : pCC σ = cycCount σ := by
  have hiff : ∀ i : Fin N, (wTo i.val (pRes σ i.val (le_of_lt i.2)) (σ i)).val = i.val ↔
      ∀ j : Fin N, σ.SameCycle i j → j ≤ i := fun i ↦ by
    have hsi_not : σ i ∉ imgF (pRes σ i.val (le_of_lt i.2)) := fun h ↦ by
      obtain ⟨j, -, hj⟩ := mem_image.mp h
      have hv := congrArg Fin.val (σ.injective hj); dsimp [pRes] at hv; omega
    obtain ⟨k, hk_eq, hk_ge, hk_lt⟩ := wTo_res σ i.val (le_of_lt i.2) (σ i) hsi_not
    have hsc : σ.SameCycle i (wTo i.val (pRes σ i.val (le_of_lt i.2)) (σ i)) :=
      ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ, Perm.mul_apply, hk_eq]⟩
    refine ⟨fun hval j hj ↦ ?_,
      fun hmax ↦ congrArg Fin.val (le_antisymm (hmax _ hsc) (le_def.mpr hk_ge))⟩
    have hpow : (σ ^ (k + 1)) i = i := by rw [pow_succ, Perm.mul_apply, hk_eq]; exact Fin.ext hval
    obtain ⟨t, -, -, ht⟩ := hj.exists_pow_eq
    have hmod : (σ ^ t) i = (σ ^ (t % (k + 1))) i := by
      conv_lhs =>
        rw [← Nat.div_add_mod t (k + 1), add_comm, pow_add, Perm.mul_apply,
          pow_mul, pow_iter σ hpow]
    rw [← ht, hmod]; rcases Nat.eq_zero_or_pos (t % (k + 1)) with hz | hp
    · rw [hz, pow_zero, Perm.one_apply]
    · have hmod_lt : t % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
      rw [← Nat.sub_add_cancel hp, pow_succ, Perm.mul_apply]
      exact le_of_lt (lt_def.mpr (hk_lt _ (by omega)))
  rw [pCC, cycCount_def, fixCount_def, Perm.cycleType_def, Multiset.card_map, ← Finset.card_def]
  let S := Finset.univ.filter fun i : Fin N ↦ σ i ≠ i ∧ ∀ j : Fin N, σ.SameCycle i j → j ≤ i
  have hpart : (Finset.univ.filter fun i : Fin N ↦
      (wTo i.val (pRes σ i.val (le_of_lt i.2)) (σ i)).val = i.val) = S ∪ fixSet σ := by
    ext i
    simp only [S, mem_filter, mem_univ, true_and, mem_union, mem_fixSet, hiff]
    refine ⟨fun h ↦ by by_cases hf : σ i = i <;> [exact Or.inr hf; exact Or.inl ⟨hf, h⟩],
      fun h ↦ h.elim And.right fun hf j hj ↦ ?_⟩
    obtain ⟨m, -, -, rfl⟩ := hj.exists_pow_eq
    have hfix : ∀ t : ℕ, (σ ^ t) i = i := fun t ↦ by
      induction t with | zero => rfl | succ t iht => rw [pow_succ', Perm.mul_apply, iht, hf]
    rw [hfix]
  have hdisj : Disjoint S (fixSet σ) := disjoint_left.mpr fun i h1 h2 ↦
    (mem_filter.mp h1).2.1 ((mem_fixSet σ i).mp h2)
  rw [hpart, card_union_of_disjoint hdisj]; congr 1; classical
  have hne : ∀ c ∈ σ.cycleFactorsFinset, c.support.Nonempty := fun c hc ↦
    (Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
  refine (card_bij (fun c hc ↦ c.support.max' (hne c hc)) (fun c hc ↦ ?_)
    (fun c₁ hc₁ c₂ hc₂ heq ↦ ?_) fun i hi ↦ ?_).symm
  · obtain ⟨_, hag⟩ := Perm.mem_cycleFactorsFinset_iff.mp hc
    let m := c.support.max' (hne c hc); have hm : m ∈ c.support := max'_mem _ _
    refine mem_filter.mpr
      ⟨mem_univ _, by rw [← hag m hm]; exact Perm.mem_support.mp hm, fun j hj ↦ ?_⟩
    obtain ⟨t, -, -, rfl⟩ := hj.exists_pow_eq
    have hpow_c : ∀ k : ℕ, (σ ^ k) m = (c ^ k) m ∧ (c ^ k) m ∈ c.support := fun k ↦ by
      induction k with
      | zero => exact ⟨rfl, hm⟩
      | succ k ih =>
        have hmem' : c ((c ^ k) m) ∈ c.support :=
          Perm.mem_support.mpr fun h ↦ Perm.mem_support.mp ih.2 (c.injective h)
        rw [pow_succ', Perm.mul_apply, ih.1, ← hag _ ih.2, pow_succ', Perm.mul_apply]
        exact ⟨rfl, hmem'⟩
    exact le_max' _ _ ((hpow_c t).1 ▸ (hpow_c t).2)
  · by_contra hne_c
    have hm1 : c₁.support.max' (hne c₁ hc₁) ∈ c₁.support := max'_mem _ _
    have hm2 : c₁.support.max' (hne c₁ hc₁) ∈ c₂.support := heq ▸ max'_mem _ _
    exact Perm.mem_support.mp hm2 ((σ.cycleFactorsFinset_pairwise_disjoint hc₁ hc₂ hne_c
      (c₁.support.max' (hne c₁ hc₁))).resolve_left (Perm.mem_support.mp hm1))
  · simp only [S, mem_filter, mem_univ, true_and] at hi
    have his : i ∈ σ.support := Perm.mem_support.mpr hi.1
    refine ⟨σ.cycleOf i, Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr his,
      le_antisymm (max'_le _ _ _ fun j hj ↦ hi.2 j ((Perm.mem_support_cycleOf_iff).mp hj).1)
        (le_max' _ _ ((Perm.mem_support_cycleOf_iff).mpr ⟨Perm.SameCycle.refl σ i, his⟩))⟩
private theorem xylamPoly_eq_dpG {R : Type*} [CommRing R] (x y lam : R) (n : ℕ) :
    xylamPoly x y lam n = evG x y lam (dpG n) := by
  have hdp := dpL_spec x y lam (2 * n) 7 (2 * n) 0 (zero_add _) [([], [[[1]]])] fun key ↦ by
    have huniv : (Finset.univ : Finset (PDP (2 * n) 0)) =
        {⟨Fin.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0⟩} := by
      ext f; simp [Subtype.ext_iff, funext_iff]
    rw [huniv, sum_singleton]
    have hend0 : eOf (Nat.zero_le (2 * n)) (Fin.elim0 : Fin 0 → Fin (2 * n)) = [] := rfl
    have hw0 : wP x y lam (Fin.elim0 : Fin 0 → Fin (2 * n)) = 1 := by simp [wP, pAC, pEC, pCC]
    rw [hend0, hw0, evK, evK, add_zero]
    change (if ([] : List ℕ) = key then evG x y lam [[[1]]] else 0) = if [] = key then 1 else 0
    split_ifs <;> simp [evG, evP, evR]
  have heq_empty := hdp []
  have hall_nil : ∀ f : PDP (2 * n) (2 * n), eOf le_rfl f.1 = [] := fun f ↦
    List.isEmpty_iff.mp ((eOf_empty le_rfl f).mpr fun i ↦ (f.1 i).isLt)
  simp only [hall_nil, ↓reduceIte] at heq_empty
  have hdp_val : evG x y lam (dpG n) = ∑ f : PDP (2 * n) (2 * n), wP x y lam f.1 := by
    dsimp only [dpG]; rw [evG_fold]; simpa [evG] using heq_empty
  rw [xylamPoly_def, hdp_val]
  let e : DPerm n ≃ PDP (2 * n) (2 * n) :=
    { toFun := fun σ ↦ ⟨σ.1, σ.1.injective, fun i ↦
        ⟨fun he ↦ ((isDPerm_def σ.1).mp σ.2 i).1 ((isOddPos_iff i).mpr he),
          fun ho ↦ ((isDPerm_def σ.1).mp σ.2 i).2 ((isEvenPos_iff i).mpr ho)⟩⟩
      invFun := fun f ↦ ⟨Equiv.ofBijective f.1 (Finite.injective_iff_bijective.mp f.2.1),
        (isDPerm_def _).mpr fun i ↦
          ⟨fun ho ↦ (f.2.2 i).1 ((isOddPos_iff i).mp ho),
            fun he ↦ (f.2.2 i).2 ((isEvenPos_iff i).mp he)⟩⟩
      left_inv := fun σ ↦ Subtype.ext (Perm.ext fun _ ↦ rfl)
      right_inv := fun f ↦ Subtype.ext (funext fun _ ↦ rfl) }
  rw [← Equiv.sum_comp e]; refine sum_congr rfl fun σ _ ↦ ?_
  have harec_pt : ∀ i : Fin (2 * n),
      pArec (σ.1 : Fin (2 * n) → Fin (2 * n)) i ↔ IsAntirecord σ.1 i := fun i ↦ by
    simp only [pArec, isAntirecord_iff]
    refine ⟨fun h j hj ↦ h (σ.1 j) fun k hk heq ↦
        absurd (σ.1.injective heq) (ne_of_lt (lt_of_le_of_lt hk hj)),
      fun h w hw ↦ ?_⟩
    obtain ⟨j, rfl⟩ := σ.1.surjective w; exact h j (not_le.mp fun hji ↦ hw j hji rfl)
  have he1 : (e σ).1 = (σ.1 : Fin (2 * n) → Fin (2 * n)) := rfl
  have harec : pAC (e σ).1 = arecCount σ.1 := by
    rw [pAC, arecCount_def]; congr 1; ext i; simp [he1, iff_iff_eq.mp (harec_pt i)]
  have herec : pEC (e σ).1 = erecCount σ.1 := by
    rw [pEC, erecCount_def]; congr 1; ext i
    simp [isExclRecord_iff, isRecord_iff, pRec, he1, iff_iff_eq.mp (harec_pt i)]
  change _ = x ^ pAC (e σ).1 * y ^ pEC (e σ).1 * lam ^ pCC (e σ).1
  rw [harec, herec, show pCC (e σ).1 = pCC σ.1 from rfl, pCC_eq]

private theorem dpG0 : dpG 0 = [[[1]]] := by rfl
private theorem dpG1 : dpG 1 = [[], [[0], [0, 1]], [[0, 0, 1]]] := by rfl
private theorem dpG2 : dpG 2 = [[], [[0, 0, 0], [0, 0, 0, 1], [0, 0, 1]],
    [[0, 0], [0, 0, 1], [0, 1, 1]], [[0, 0, 0], [0, 0, 0, 2]], [[0, 0, 0, 0, 1]]] := by rfl
private theorem dpG3 : dpG 3 = [[], [[0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1], [0, 0, 0, 2, 2],
    [0, 0, 1, 1]], [[0, 0, 0, 0], [0, 0, 0, 2, 2], [0, 0, 3, 4, 3], [0, 1, 2, 3]],
    [[0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 2], [0, 1, 2, 3, 2], [0, 1, 3, 1]],
    [[0, 0, 0, 0], [0, 0, 0, 0, 2], [0, 0, 0, 2, 3]],
    [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 3]], [[0, 0, 0, 0, 0, 0, 1]]] := by rfl
private theorem dpG4 : dpG 4 = [[], [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 3, 3, 1],
    [0, 0, 0, 3, 8, 8, 3], [0, 0, 2, 6, 8, 4], [0, 0, 1, 3, 2]],
    [[0, 0, 0, 0, 0, 0], [0, 0, 0, 3, 8, 8, 3], [0, 0, 5, 15, 23, 17, 6],
    [0, 2, 8, 22, 23, 11], [0, 1, 7, 9, 5]], [[0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 6, 8, 4, 2, 2],
    [0, 2, 8, 22, 23, 15, 4], [0, 2, 18, 27, 24, 8], [0, 4, 8, 11, 6]],
    [[0, 0, 0, 0, 0, 0], [0, 0, 1, 3, 2, 4, 4], [0, 1, 7, 9, 11, 8, 8], [0, 4, 8, 13, 10, 8],
    [0, 1, 6, 6, 1]], [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 2, 0, 3], [0, 0, 0, 2, 4, 8, 3],
    [0, 0, 0, 2, 8, 4]], [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 3], [0, 0, 0, 0, 0, 3, 6]],
    [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 4]], [[0, 0, 0, 0, 0, 0, 0, 0, 1]]] := by rfl
private theorem dpG5 : dpG 5 = [[], [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 3, 12, 19, 15, 6, 1],
    [0, 0, 0, 11, 41, 61, 47, 20, 4], [0, 0, 8, 35, 65, 67, 39, 10], [0, 0, 6, 26, 44, 34, 10],
    [0, 0, 3, 9, 9, 3]], [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 11, 41, 61, 47, 20, 4],
    [0, 0, 19, 83, 158, 180, 129, 53, 10], [0, 8, 48, 145, 247, 227, 111, 26],
    [0, 6, 51, 131, 152, 95, 29], [0, 3, 17, 34, 33, 13]], [[0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 8, 35, 65, 67, 41, 16, 6, 2], [0, 8, 48, 145, 247, 233, 127, 42, 6],
    [0, 13, 105, 277, 347, 263, 124, 28], [0, 25, 105, 191, 214, 132, 39],
    [0, 8, 36, 62, 44, 15]], [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 6, 26, 44, 40, 26, 16, 6],
    [0, 6, 51, 131, 162, 125, 75, 36, 15], [0, 25, 105, 195, 228, 170, 85, 28],
    [0, 18, 84, 163, 152, 89, 23], [0, 11, 34, 41, 34, 10]], [[0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 3, 9, 13, 15, 16, 8, 3, 3], [0, 3, 17, 38, 49, 57, 50, 34, 6],
    [0, 8, 36, 66, 80, 75, 59, 23], [0, 11, 34, 49, 52, 38, 20], [0, 2, 10, 19, 10, 1]],
    [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 6, 4, 6, 6], [0, 0, 0, 2, 14, 20, 22, 12, 15],
    [0, 0, 0, 8, 18, 31, 26, 15], [0, 0, 0, 2, 15, 20, 5]], [[0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 3, 3, 0, 4], [0, 0, 0, 0, 0, 3, 6, 15, 4], [0, 0, 0, 0, 0, 3, 15, 10]],
    [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 4], [0, 0, 0, 0, 0, 0, 0, 4, 10]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 5]],
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]] := by rfl

section EvalSmall
variable {R : Type*} [CommRing R]

/-- Exact value `P_0(x, y, λ) = 1`. -/
theorem xylamPoly_zero (x y lam : R) : xylamPoly x y lam 0 = 1 := by
  rw [xylamPoly_eq_dpG, dpG0]; simp [evG, evP, evR]

/-- Exact value `P_1(x, y, λ) = γ_0`. -/
theorem xylamPoly_one (x y lam : R) : xylamPoly x y lam 1 = xylamGamma0 x y lam := by
  rw [xylamPoly_eq_dpG, dpG1]; simp only [evG, evP, evR, xylamGamma0_def]; ring

/-- Exact value `P_2(x, y, λ) = γ_0^2 + β_1`. -/
theorem xylamPoly_two (x y lam : R) :
    xylamPoly x y lam 2 = xylamGamma0 x y lam ^ 2 + xylamBeta1 x y lam := by
  rw [xylamPoly_eq_dpG, dpG2]; simp only [evG, evP, evR, xylamGamma0_def, xylamBeta1_def]; ring

/-- Exact value `P_3(x, y, λ) = γ_0^3 + 2 γ_0 β_1 + β_1 γ_1`. -/
theorem xylamPoly_three (x y lam : R) : xylamPoly x y lam 3 = xylamGamma0 x y lam ^ 3 +
    2 * xylamGamma0 x y lam * xylamBeta1 x y lam + xylamBeta1 x y lam * xylamGamma1 x y lam := by
  rw [xylamPoly_eq_dpG, dpG3]
  simp only [evG, evP, evR, xylamGamma0_def, xylamBeta1_def, xylamGamma1_def]; ring

/-- Exact value `P_4(x, y, λ)` in terms of `γ_0, β_1, γ_1, β_2 = D`. -/
theorem xylamPoly_four (x y lam : R) : xylamPoly x y lam 4 = xylamGamma0 x y lam ^ 4 +
    3 * xylamGamma0 x y lam ^ 2 * xylamBeta1 x y lam +
    2 * xylamGamma0 x y lam * xylamBeta1 x y lam * xylamGamma1 x y lam + xylamBeta1 x y lam ^ 2 +
    xylamBeta1 x y lam * xylamGamma1 x y lam ^ 2 + xylamBeta1 x y lam * xylamDenD x y lam := by
  rw [xylamPoly_eq_dpG, dpG4]
  simp only [evG, evP, evR, xylamGamma0_def, xylamBeta1_def, xylamGamma1_def, xylamDenD_def]; ring

/-- Exact value `P_5(x, y, λ)` in terms of `γ_0, β_1, γ_1, β_2 = D, N`. -/
theorem xylamPoly_five (x y lam : R) : xylamPoly x y lam 5 = xylamGamma0 x y lam ^ 5 +
    4 * xylamGamma0 x y lam ^ 3 * xylamBeta1 x y lam +
    3 * xylamGamma0 x y lam ^ 2 * xylamBeta1 x y lam * xylamGamma1 x y lam +
    3 * xylamGamma0 x y lam * xylamBeta1 x y lam ^ 2 +
    2 * xylamGamma0 x y lam * xylamBeta1 x y lam * xylamGamma1 x y lam ^ 2 +
    2 * xylamGamma0 x y lam * xylamBeta1 x y lam * xylamDenD x y lam +
    2 * xylamBeta1 x y lam ^ 2 * xylamGamma1 x y lam +
    xylamBeta1 x y lam * xylamGamma1 x y lam ^ 3 +
    2 * xylamBeta1 x y lam * xylamGamma1 x y lam * xylamDenD x y lam +
    xylamBeta1 x y lam * xylamNumN x y lam := by
  rw [xylamPoly_eq_dpG, dpG5]
  simp only [evG, evP, evR, xylamGamma0_def, xylamBeta1_def, xylamGamma1_def,
    xylamDenD_def, xylamNumN_def]; ring

end EvalSmall

end DP

end

end Papers.arxiv_2212_07232
