module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Ankit Garg, Neeraj
   Kayal, Chandan Saha, Bhargav Thankey, "Low-depth arithmetic circuit lower bounds via shifted
   partials", arXiv:2211.07691, https://arxiv.org/abs/2211.07691. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07691.Defs
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Papers.arxiv_2211_07691.HomogSeries

/-!
# Low-Depth Formula and Circuit Homogenization (LST Lemma 11)

Self-contained formalization of the constant-depth homogenization lemma of Limaye, Srinivasan, and
Tavenas (Lemma 11 in `lst1`, cited in `sec_low_depth_lb.tex:316-329`) over any field `K` of
characteristic `0` or `> d`:

- `homogenizeSPFormula`: converts any `SPFormula K N` of product-depth `Δ` into a family of
  homogeneous `SPFormula K N` formulas computing `homogeneousComponent b F.polynomial` for all
  `b ≤ d`, with product-depth `≤ 2 * Δ` and `nodeCount ≤ (homogFactor d) ^ Δ * F.nodeCount`.
- `homogenizeSPCircuit`: combining `SPCircuit.toSPFormula` (`CslibFrontier`) with
  `homogenizeSPFormula`, converts any simple `SPCircuit K N` of product-depth `Δ` computing a
  degree-`d` homogeneous polynomial into a homogeneous `SPFormula K N` of product-depth `≤ 2 * Δ`
  and `nodeCount ≤ (homogFactor d) ^ Δ * (C.size + N + 1) ^ (2 * Δ + 1)`.
-/

public section

namespace Papers.arxiv_2211_07691

open MvPolynomial Cslib.Circuits.Arithmetic

variable {K : Type*} [Field K]

section Homogenization

/-- Per-product-layer size blowup factor `16 * (d + 2)^3 * 4^d` for homogenizing up to
degree `d`. -/
@[expose]
def homogFactor (d : ℕ) : ℕ := 16 * (d + 2) ^ 3 * 4 ^ d

theorem homogFactor_eq (d : ℕ) : homogFactor d = 16 * (d + 2) ^ 3 * 4 ^ d := rfl

/-- Helper: build an `SPFormula.add` from a list of `(coeff, formula)` pairs. -/
private def mkAddList {N : ℕ} (L : List (K × SPFormula K N)) : SPFormula K N :=
  SPFormula.add (fun i : Fin L.length => (L.get i).1) (fun i : Fin L.length => (L.get i).2)

private theorem polynomial_mkAddList {N : ℕ} (L : List (K × SPFormula K N)) :
    (mkAddList L).polynomial = (L.map fun p => C p.1 * p.2.polynomial).sum := by
  rw [mkAddList, SPFormula.polynomial_add, ← List.sum_ofFn]
  congr 1
  exact List.ext_get (by simp) fun i _ _ => by simp

omit [Field K] in
private theorem productDepth_mkAddList_le {N : ℕ} (L : List (K × SPFormula K N)) {Δ : ℕ}
    (h : ∀ p ∈ L, p.2.productDepth ≤ Δ) :
    (mkAddList L).productDepth ≤ Δ := by
  rw [mkAddList, SPFormula.productDepth_add, Finset.sup_le_iff]
  intro i _
  exact h (L.get i) (List.get_mem L i)

omit [Field K] in
private theorem nodeCount_mkAddList {N : ℕ} (L : List (K × SPFormula K N)) :
    (mkAddList L).nodeCount = (L.map fun p => p.2.nodeCount).sum + 1 := by
  rw [mkAddList, Cslib.Circuits.Formula.nodeCount_gate]
  congr 1
  rw [← List.sum_ofFn]
  congr 1
  exact List.ext_get (by simp) fun i _ _ => by simp

private theorem isHomogeneousFormula_mkAddList {N d : ℕ} (L : List (K × SPFormula K N))
    (hhom : ∀ p ∈ L, IsHomogeneousFormula p.2 ∧ p.2.polynomial.IsHomogeneous d) :
    IsHomogeneousFormula (mkAddList L) := by
  refine ⟨⟨d, ?_⟩, fun i => (hhom (L.get i) (List.get_mem L i)).1⟩
  change (mkAddList L).polynomial.IsHomogeneous d
  rw [polynomial_mkAddList]
  have hsum : ∀ M : List (K × SPFormula K N),
      (∀ p ∈ M, p.2.polynomial.IsHomogeneous d) →
      (M.map fun p => C p.1 * p.2.polynomial).sum.IsHomogeneous d := by
    intro M hM
    induction M with
    | nil => exact isHomogeneous_zero _ _ _
    | cons p ps ihM =>
      simp only [List.map_cons, List.sum_cons]
      exact ((hM p (List.mem_cons_self ..)).C_mul p.1).add
        (ihM fun q hq => hM q (List.mem_cons_of_mem _ hq))
  exact hsum L fun p hp => (hhom p hp).2

/-- Helper: build an `SPFormula.mul` from a list of formulas. -/
private def mkMulList {N : ℕ} (L : List (SPFormula K N)) : SPFormula K N :=
  SPFormula.mul (fun i : Fin L.length => L.get i)

private theorem polynomial_mkMulList {N : ℕ} (L : List (SPFormula K N)) :
    (mkMulList L).polynomial = (L.map SPFormula.polynomial).prod := by
  rw [mkMulList, SPFormula.polynomial_mul, ← List.prod_ofFn]
  congr 1
  exact List.ext_get (by simp) fun i _ _ => by simp

omit [Field K] in
private theorem productDepth_mkMulList_le {N : ℕ} (L : List (SPFormula K N)) {Δ : ℕ}
    (h : ∀ F ∈ L, F.productDepth ≤ Δ) :
    (mkMulList L).productDepth ≤ Δ + 1 := by
  rw [mkMulList, SPFormula.productDepth_mul]
  refine Nat.add_le_add_right (Finset.sup_le fun i _ => h (L.get i) (List.get_mem L i)) 1

omit [Field K] in
private theorem nodeCount_mkMulList {N : ℕ} (L : List (SPFormula K N)) :
    (mkMulList L).nodeCount = (L.map Cslib.Circuits.Formula.nodeCount).sum + 1 := by
  rw [mkMulList, Cslib.Circuits.Formula.nodeCount_gate]
  congr 1
  rw [← List.sum_ofFn]
  congr 1
  exact List.ext_get (by simp) fun i _ _ => by simp

private theorem isHomogeneousFormula_mkMulList {N : ℕ} (L : List (SPFormula K N))
    (hhom : ∀ F ∈ L, IsHomogeneousFormula F ∧ ∃ b, F.polynomial.IsHomogeneous b) :
    IsHomogeneousFormula (mkMulList L) := by
  have hprod : ∀ M : List (SPFormula K N),
      (∀ F ∈ M, ∃ b, F.polynomial.IsHomogeneous b) →
      ∃ B, (M.map SPFormula.polynomial).prod.IsHomogeneous B := by
    intro M hM
    induction M with
    | nil => exact ⟨0, isHomogeneous_one _ _⟩
    | cons F Fs ihM =>
      obtain ⟨b, hb⟩ := hM F (List.mem_cons_self ..)
      obtain ⟨B, hB⟩ := ihM fun G hG => hM G (List.mem_cons_of_mem _ hG)
      exact ⟨b + B, by simp only [List.map_cons, List.prod_cons]; exact hb.mul hB⟩
  refine ⟨?_, fun i => (hhom (L.get i) (List.get_mem L i)).1⟩
  change ∃ d, (mkMulList L).polynomial.IsHomogeneous d
  rw [polynomial_mkMulList]
  exact hprod L fun F hF => (hhom F hF).2

/-- Helper: list sum bound when every element is bounded by `M`. -/
private theorem list_sum_le_length_mul {α : Type*} (L : List α) (f : α → ℕ) (M : ℕ)
    (h : ∀ x ∈ L, f x ≤ M) : (L.map f).sum ≤ L.length * M := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

/-- **Formula Homogenization (LST Lemma 11, formula form)**: over any field `K` with
`ringChar K = 0 ∨ d < ringChar K`, for every `F : SPFormula K N` there exist homogeneous formulas
`H : Fin (d + 1) → SPFormula K N` computing `homogeneousComponent b F.polynomial` for every
`b ≤ d`, with `productDepth ≤ 2 * F.productDepth` and
`nodeCount ≤ (homogFactor d) ^ F.productDepth * F.nodeCount`. -/
theorem homogenizeSPFormula {N d : ℕ} (hchar : ringChar K = 0 ∨ d < ringChar K)
    (F : SPFormula K N) :
    ∃ H : Fin (d + 1) → SPFormula K N,
      ∀ b : Fin (d + 1),
        IsHomogeneousFormula (H b) ∧
        (H b).polynomial = homogeneousComponent b.1 F.polynomial ∧
        (H b).productDepth ≤ 2 * F.productDepth ∧
        (H b).nodeCount ≤ (homogFactor d) ^ F.productDepth * F.nodeCount := by
  classical
  induction F with
  | input v =>
    refine ⟨fun b => if b.1 = 1 then .input v else SPFormula.zero, fun b => ?_⟩
    dsimp only
    split_ifs with hb
    · refine ⟨isHomogeneousFormula_input v, ?_, by simp, by simp⟩
      rw [SPFormula.polynomial_input, hb]
      ext m
      rw [coeff_homogeneousComponent]
      split_ifs with hm
      · rfl
      · by_contra hne
        exact hm (by simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using
          isHomogeneous_X K v hne)
    · refine ⟨isHomogeneousFormula_zero, ?_, by simp, by simp⟩
      rw [SPFormula.polynomial_zero, SPFormula.polynomial_input]
      symm
      exact homogeneousComponent_eq_zero' b.1 (X v) fun m hm => by
        have hm_deg : m.degree = 1 := by
          simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using
            isHomogeneous_X K v (mem_support_iff.mp hm)
        omega
  | gate op args ih =>
    cases op with
    | const a =>
      refine ⟨fun b => if b.1 = 0 then SPFormula.const a else SPFormula.zero, fun b => ?_⟩
      dsimp only
      split_ifs with hb
      · refine ⟨⟨⟨0, by rw [SPFormula.polynomial_const]; exact isHomogeneous_C _ _⟩,
            fun j => j.elim0⟩, ?_, by simp, ?_⟩
        · rw [SPFormula.polynomial_const, hb]
          have heq : SPFormula.polynomial (.gate (.const a) args : SPFormula K N) = C a := rfl
          rw [heq]
          ext m
          rw [coeff_homogeneousComponent]
          split_ifs with hm
          · rfl
          · by_contra hne
            exact hm (by simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using
              isHomogeneous_C (Fin N) a hne)
        · rw [SPFormula.nodeCount_const, Cslib.Circuits.Formula.nodeCount_gate]
          simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, mul_one]
          exact Nat.one_le_pow _ _ (by unfold homogFactor; positivity)
      · refine ⟨isHomogeneousFormula_zero, ?_, by simp, ?_⟩
        · rw [SPFormula.polynomial_zero]
          have heq : SPFormula.polynomial (.gate (.const a) args : SPFormula K N) = C a := rfl
          rw [heq]
          symm
          exact homogeneousComponent_eq_zero' b.1 (C a) fun m hm => by
            have hm_deg : m.degree = 0 := by
              simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using
                isHomogeneous_C (Fin N) a (MvPolynomial.mem_support_iff.mp hm)
            omega
        · rw [SPFormula.nodeCount_zero, Cslib.Circuits.Formula.nodeCount_gate]
          simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, mul_one]
          exact Nat.one_le_pow _ _ (by unfold homogFactor; positivity)
    | add m c =>
      choose Hchild hHchild using ih
      refine ⟨fun b => SPFormula.add c (fun j => Hchild j b), fun b => ?_⟩
      have hpd_j : ∀ j : Fin m, SPFormula.productDepth (args j) ≤
        (SPFormula.add c args).productDepth :=
        fun j => by
          rw [SPFormula.productDepth_add]
          exact Finset.le_sup (f := fun i => SPFormula.productDepth (args i)) (Finset.mem_univ j)
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine ⟨⟨b.1, ?_⟩, fun j => (hHchild j b).1⟩
        rw [SPFormula.polynomial_add]
        refine IsHomogeneous.sum _ _ _ fun j _ => ?_
        rw [(hHchild j b).2.1]
        exact (homogeneousComponent_isHomogeneous b.1 _).C_mul (c j)
      · rw [SPFormula.polynomial_add, SPFormula.polynomial_add, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(hHchild j b).2.1, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul]
      · rw [SPFormula.productDepth_add, Finset.sup_le_iff]
        intro j _
        exact (hHchild j b).2.2.1.trans (Nat.mul_le_mul_left 2 (hpd_j j))
      · rw [Cslib.Circuits.Formula.nodeCount_gate, Cslib.Circuits.Formula.nodeCount_gate]
        have h1 : 1 ≤ (homogFactor d) ^ (SPFormula.add c args).productDepth :=
          Nat.one_le_pow _ _ (by unfold homogFactor; positivity)
        calc (∑ j : Fin m, (Hchild j b).nodeCount) + 1
            ≤ (∑ j : Fin m, (homogFactor d) ^ (SPFormula.productDepth (args j)) *
                (args j).nodeCount) + 1 :=
              Nat.add_le_add_right (Finset.sum_le_sum fun j _ => (hHchild j b).2.2.2) 1
          _ ≤ (∑ j : Fin m, (homogFactor d) ^ (SPFormula.add c args).productDepth *
                (args j).nodeCount) + (homogFactor d) ^ (SPFormula.add c args).productDepth := by
              refine Nat.add_le_add (Finset.sum_le_sum fun j _ => ?_) h1
              exact Nat.mul_le_mul_right _
                (Nat.pow_le_pow_right (by unfold homogFactor; positivity) (hpd_j j))
          _ = (homogFactor d) ^ (SPFormula.add c args).productDepth *
                ((∑ j : Fin m, (args j).nodeCount) + 1) := by
              rw [← Finset.mul_sum, mul_add, mul_one]
    | mul m =>
      choose Hchild hHchild using ih
      set Δ₀ : ℕ := Finset.univ.sup fun j : Fin m => SPFormula.productDepth (args j)
      have hpd_mul : (SPFormula.mul args).productDepth = Δ₀ + 1 := SPFormula.productDepth_mul args
      have hpd_j : ∀ j : Fin m, SPFormula.productDepth (args j) ≤ Δ₀ := fun j =>
        Finset.le_sup (f := fun i => SPFormula.productDepth (args i)) (Finset.mem_univ j)
      let c0 (j : Fin m) : K := (SPFormula.polynomial (args j)).coeff 0
      have hhc0_eq : ∀ j : Fin m,
          homogeneousComponent 0 (SPFormula.polynomial (args j)) = C (c0 j) := fun j => by
        ext e
        rw [coeff_homogeneousComponent, coeff_C]
        by_cases he : e = 0
        · subst he; simp [c0]
        · have hdeg_ne : Finsupp.degree e ≠ 0 := by
            intro h0
            apply he
            ext i
            have hle : e i ≤ e.degree := by
              change e i ≤ ∑ x ∈ e.support, e x
              by_cases hi : i ∈ e.support
              · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
              · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
            change e i = 0
            omega
          simp [Ne.symm he, hdeg_ne]
      let Z : List (Fin m) := (List.finRange m).filter fun j => decide (c0 j = 0)
      let NZ : List (Fin m) := (List.finRange m).filter fun j => decide (c0 j ≠ 0)
      have hZ_nodup : Z.Nodup := (List.nodup_finRange m).filter _
      have hNZ_nodup : NZ.Nodup := (List.nodup_finRange m).filter _
      by_cases hZbig : d < Z.length
      · refine ⟨fun _ => SPFormula.zero, fun b => ?_⟩
        refine ⟨isHomogeneousFormula_zero, ?_, by simp, ?_⟩
        · rw [SPFormula.polynomial_zero, SPFormula.polynomial_mul]
          symm
          let Zfin : Finset (Fin m) := Z.toFinset
          rw [← Finset.prod_mul_prod_compl Zfin, homogeneousComponent_mul]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hsum : x.1 + x.2 = b.1 := Finset.mem_antidiagonal.mp hx
          have hZ0 : homogeneousComponent x.1 (∏ j ∈ Zfin, SPFormula.polynomial (args j)) = 0 := by
            have hprod_list : ∏ j ∈ Zfin, SPFormula.polynomial (args j) =
                (Z.map fun j => SPFormula.polynomial (args j)).prod := by
              rw [← List.prod_toFinset _ hZ_nodup]
            rw [hprod_list, homogeneousComponent_list_prod_eq_fixedLenComps]
            · have hempty :
                  fixedLenComps (Z.map fun j => SPFormula.polynomial (args j)).length x.1 = [] := by
                rw [List.eq_nil_iff_forall_not_mem]
                intro l hl
                obtain ⟨hlen, hpos, hlsum⟩ := mem_fixedLenComps_spec _ _ l hl
                have hge : l.length ≤ l.sum := by
                  clear hlen hlsum hl
                  induction l with
                  | nil => simp
                  | cons y ys ihl =>
                    simp only [List.length_cons, List.sum_cons]
                    have hy := hpos y (List.mem_cons_self ..)
                    have hys := ihl fun z hz => hpos z (List.mem_cons_of_mem _ hz)
                    omega
                rw [List.length_map] at hlen
                omega
              rw [hempty]; simp
            · intro p hp
              rw [List.mem_map] at hp
              obtain ⟨j, hj, rfl⟩ := hp
              have hc : c0 j = 0 := of_decide_eq_true (List.mem_filter.mp hj).2
              rw [hhc0_eq j, hc, map_zero]
          rw [hZ0, zero_mul]
        · rw [SPFormula.nodeCount_zero]
          exact Nat.mul_pos (Nat.pow_pos (by unfold homogFactor; positivity))
            (by rw [Cslib.Circuits.Formula.nodeCount_gate]; omega)
      · push Not at hZbig
        let M : Fin m → ℕ := fun j => (homogFactor d) ^ Δ₀ * (args j).nodeCount
        have hHchild_le : ∀ (j : Fin m) (b : Fin (d + 1)), (Hchild j b).nodeCount ≤ M j :=
          fun j b => (hHchild j b).2.2.2.trans (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right (by unfold homogFactor; positivity) (hpd_j j)))
        let getH (j : Fin m) (a : ℕ) : SPFormula K N :=
          if ha : a < d + 1 then Hchild j ⟨a, ha⟩ else SPFormula.zero
        have hgetH_spec : ∀ (j : Fin m) (a : ℕ) (ha : a ≤ d),
            IsHomogeneousFormula (getH j a) ∧
            (getH j a).polynomial = homogeneousComponent a (SPFormula.polynomial (args j)) ∧
            (getH j a).productDepth ≤ 2 * Δ₀ ∧
            (getH j a).nodeCount ≤ M j := fun j a ha => by
          have hlt : a < d + 1 := Nat.lt_succ_of_le ha
          simp only [getH, hlt, ↓reduceDIte]
          exact ⟨(hHchild j ⟨a, hlt⟩).1, (hHchild j ⟨a, hlt⟩).2.1,
            (hHchild j ⟨a, hlt⟩).2.2.1.trans (Nat.mul_le_mul_left 2 (hpd_j j)),
            hHchild_le j ⟨a, hlt⟩⟩
        let logCoeff (j : Fin m) (l : List ℕ) : K :=
          ((-1 : K) ^ (l.length - 1) * (l.length : K)⁻¹) * (c0 j)⁻¹ ^ l.length
        let logForm (j : Fin m) (b : ℕ) : SPFormula K N :=
          mkAddList ((posComps b).map fun l => (logCoeff j l, mkMulList (l.map (getH j))))
        let SForm (b : ℕ) : SPFormula K N :=
          mkAddList (NZ.map fun j => (1, logForm j b))
        let Cprod : K := (NZ.map c0).prod
        let termList (b : ℕ) : List (K × SPFormula K N) :=
          (List.range (b + 1)).flatMap fun b₁ =>
            (fixedLenComps Z.length b₁).flatMap fun lZ =>
              (posComps (b - b₁)).map fun lNZ =>
                (Cprod * ((lNZ.length.factorial : ℕ) : K)⁻¹,
                  mkMulList (List.zipWith getH Z lZ ++ lNZ.map SForm))
        let Hfinal (b : Fin (d + 1)) : SPFormula K N :=
          if b.1 = 0 then
            if Z.length = 0 then SPFormula.const Cprod else SPFormula.zero
          else mkAddList (termList b.1)
        have hlogForm_spec : ∀ j ∈ NZ, ∀ b, 1 ≤ b → b ≤ d →
            IsHomogeneousFormula (logForm j b) ∧
            (logForm j b).polynomial =
              homogeneousComponent b (truncLog (K := K) d
                ((c0 j)⁻¹ • (SPFormula.polynomial (args j) - C (c0 j)))) ∧
            (logForm j b).productDepth ≤ 2 * Δ₀ + 1 ∧
            (logForm j b).nodeCount ≤ 1 + 2 ^ d * (d * M j + 1) := by
          intro j _ b hb1 hbd
          let hj_poly := (c0 j)⁻¹ • (SPFormula.polynomial (args j) - C (c0 j))
          let f_j (a : ℕ) : MvPolynomial (Fin N) K := homogeneousComponent a hj_poly
          have hfj_eq : ∀ a, 1 ≤ a → a ≤ d →
              f_j a = C (c0 j)⁻¹ * homogeneousComponent a (SPFormula.polynomial (args j)) := by
            intro a ha1 _
            dsimp only [f_j, hj_poly]
            rw [map_smul, map_sub, smul_eq_C_mul]
            have hC0 : homogeneousComponent a (C (c0 j) : MvPolynomial (Fin N) K) = 0 :=
              homogeneousComponent_eq_zero' a (C (c0 j)) fun e he => by
                have he_deg : e.degree = 0 := by
                  simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using
                    isHomogeneous_C (Fin N) (c0 j) (MvPolynomial.mem_support_iff.mp he)
                omega
            rw [hC0, sub_zero]
          have hlog_eq : homogeneousComponent b (truncLog (K := K) d hj_poly) =
              ((posComps b).map fun l =>
                C (logCoeff j l) * (l.map fun a => (getH j a).polynomial).prod).sum := by
            have hhj0 : homogeneousComponent 0 hj_poly = 0 := by
              dsimp only [hj_poly]
              rw [map_smul, map_sub, hhc0_eq j]
              have hCself : homogeneousComponent 0 (C (c0 j) : MvPolynomial (Fin N) K) =
                C (c0 j) := by
                ext e; rw [coeff_homogeneousComponent, coeff_C]
                by_cases he : e = 0
                · subst he; simp
                · have hdeg : e.degree ≠ 0 := by
                    intro h0; apply he; ext i
                    have hle : e i ≤ e.degree := by
                      change e i ≤ ∑ u ∈ e.support, e u
                      by_cases hi : i ∈ e.support
                      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
                      · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
                    change e i = 0; omega
                  simp [Ne.symm he, hdeg]
              rw [hCself, sub_self, smul_zero]
            set P_trunc := ∑ a ∈ Finset.Icc 1 d, f_j a
            have hdiff : ∀ a ≤ d, homogeneousComponent a (hj_poly - P_trunc) = 0 := fun a ha => by
              rw [map_sub, sub_eq_zero]
              by_cases ha1 : 1 ≤ a
              · dsimp only [P_trunc]
                rw [map_sum, Finset.sum_eq_single a]
                · symm
                  ext e; rw [coeff_homogeneousComponent]
                  split_ifs with he
                  · rfl
                  · by_contra hne
                    exact he (by simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using
                      homogeneousComponent_isHomogeneous a hj_poly (Ne.symm hne))
                · intro r _ hne
                  exact homogeneousComponent_eq_zero' a (f_j r) fun e he => by
                    have he_deg : e.degree = r := by
                      simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using
                        homogeneousComponent_isHomogeneous r hj_poly (mem_support_iff.mp he)
                    omega
                · intro h; exact absurd (Finset.mem_Icc.mpr ⟨ha1, ha⟩) h
              · have ha0 : a = 0 := by omega
                subst ha0
                rw [hhj0]
                dsimp only [P_trunc]
                rw [map_sum]
                symm
                refine Finset.sum_eq_zero fun r hr => ?_
                have hr1 := (Finset.mem_Icc.mp hr).1
                exact homogeneousComponent_eq_zero' 0 (f_j r) fun e he => by
                  have he_deg : e.degree = r := by
                    simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using
                      homogeneousComponent_isHomogeneous r hj_poly (mem_support_iff.mp he)
                  omega
            have hpow_same : ∀ r, homogeneousComponent b (hj_poly ^ r) =
                homogeneousComponent b (P_trunc ^ r) := by
              intro r
              suffices ∀ k ≤ d, homogeneousComponent k (hj_poly ^ r) =
                  homogeneousComponent k (P_trunc ^ r) from this b hbd
              induction r with
              | zero => intro _ _; rfl
              | succ r ihr =>
                intro k hk
                rw [pow_succ, pow_succ, homogeneousComponent_mul, homogeneousComponent_mul]
                refine Finset.sum_congr rfl fun x hx => ?_
                have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
                have h2 : homogeneousComponent x.2 hj_poly = homogeneousComponent x.2 P_trunc := by
                  have h := hdiff x.2 (by omega)
                  rwa [map_sub, sub_eq_zero] at h
                rw [ihr x.1 (by omega), h2]
            let cLog (r : ℕ) : K := if r = 0 then 0 else (-1 : K) ^ (r - 1) * (r : K)⁻¹
            have htr : homogeneousComponent b (truncLog (K := K) d hj_poly) =
                homogeneousComponent b (∑ r ∈ Finset.range (d + 1), cLog r • P_trunc ^ r) := by
              rw [truncLog_eq_sum]
              rw [map_sum, map_sum, Finset.sum_range_succ']
              simp only [cLog, ↓reduceIte, zero_smul, map_zero, add_zero]
              have hIcc : Finset.Icc 1 d = (Finset.range d).image (· + 1) := by
                ext r; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
                exact ⟨fun ⟨h1, h2⟩ => ⟨r - 1, by omega, by omega⟩, fun ⟨u, hu, h⟩ => by omega⟩
              rw [hIcc, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
              refine Finset.sum_congr rfl fun r _ => ?_
              simp only [Nat.succ_ne_zero, ↓reduceIte, map_smul, hpow_same]
            rw [htr, homogeneousComponent_poly_of_sum_eq_posComps cLog f_j
              (fun a _ => homogeneousComponent_isHomogeneous a hj_poly) hbd]
            congr 1
            refine List.map_congr_left fun l hl => ?_
            obtain ⟨hpos, hsum, _⟩ := mem_posComps_spec b l hl
            have hlen_ne : l.length ≠ 0 := by
              intro h0
              rw [List.length_eq_zero_iff.mp h0, List.sum_nil] at hsum
              omega
            have hprod_pull : (l.map f_j).prod =
                C ((c0 j)⁻¹ ^ l.length) * (l.map fun a => (getH j a).polynomial).prod := by
              have hbound : ∀ a ∈ l, 1 ≤ a ∧ a ≤ d := fun a ha => by
                refine ⟨hpos a ha, ?_⟩
                have hle : a ≤ l.sum := List.le_sum_of_mem ha
                omega
              suffices ∀ l' : List ℕ, (∀ a ∈ l', 1 ≤ a ∧ a ≤ d) →
                  (l'.map f_j).prod =
                    C ((c0 j)⁻¹ ^ l'.length) * (l'.map fun a => (getH j a).polynomial).prod from
                this l hbound
              intro l' hbd'
              induction l' with
              | nil => simp
              | cons a ls ihl =>
                have ha := hbd' a (List.mem_cons_self ..)
                simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', map_mul]
                rw [hfj_eq a ha.1 ha.2, (hgetH_spec j a ha.2).2.1,
                  ihl fun x hx => hbd' x (List.mem_cons_of_mem _ hx)]
                ring
            rw [hprod_pull]
            simp only [cLog, logCoeff, hlen_ne, ↓reduceIte, map_mul, mul_assoc]
          refine ⟨?_, ?_, ?_, ?_⟩
          · refine isHomogeneousFormula_mkAddList (d := b) _ fun p hp => ?_
            rw [List.mem_map] at hp
            obtain ⟨l, hl, rfl⟩ := hp
            obtain ⟨hpos, hsum, _⟩ := mem_posComps_spec b l hl
            refine ⟨isHomogeneousFormula_mkMulList _ fun G hG => ?_, ?_⟩
            · rw [List.mem_map] at hG
              obtain ⟨a, ha, rfl⟩ := hG
              have had : a ≤ d := (List.le_sum_of_mem ha).trans (by omega)
              refine ⟨(hgetH_spec j a had).1, a, ?_⟩
              rw [(hgetH_spec j a had).2.1]
              exact homogeneousComponent_isHomogeneous a _
            · rw [polynomial_mkMulList, ← hsum]
              suffices ∀ L : List ℕ, (∀ a ∈ L, a ≤ d) →
                  ((L.map (getH j)).map SPFormula.polynomial).prod.IsHomogeneous L.sum from
                this l fun a ha => (List.le_sum_of_mem ha).trans (by omega)
              intro L hbound
              induction L with
              | nil => simp [isHomogeneous_one]
              | cons a ls ihl =>
                simp only [List.map_cons, List.prod_cons, List.sum_cons]
                have had := hbound a (List.mem_cons_self ..)
                have h1 : (getH j a).polynomial.IsHomogeneous a := by
                  rw [(hgetH_spec j a had).2.1]; exact homogeneousComponent_isHomogeneous a _
                exact h1.mul (ihl fun x hx => hbound x (List.mem_cons_of_mem _ hx))
          · rw [polynomial_mkAddList, List.map_map, hlog_eq]
            congr 1
            refine List.map_congr_left fun l _ => ?_
            simp only [Function.comp_def, polynomial_mkMulList, List.map_map]
          · refine productDepth_mkAddList_le _ fun p hp => ?_
            rw [List.mem_map] at hp
            obtain ⟨l, hl, rfl⟩ := hp
            refine productDepth_mkMulList_le _ fun G hG => ?_
            rw [List.mem_map] at hG
            obtain ⟨a, ha, rfl⟩ := hG
            have had : a ≤ d := (List.le_sum_of_mem ha).trans (by
              have := (mem_posComps_spec b l hl).2.1; omega)
            exact (hgetH_spec j a had).2.2.1
          · rw [nodeCount_mkAddList, List.map_map]
            simp only [Function.comp_def]
            have hbound : ∀ l ∈ posComps b,
                (mkMulList (l.map (getH j))).nodeCount ≤ d * M j + 1 := fun l hl => by
              rw [nodeCount_mkMulList, List.map_map]
              refine Nat.add_le_add_right ?_ 1
              have hlen : l.length ≤ d := (mem_posComps_spec b l hl).2.2.trans hbd
              have hsum := list_sum_le_length_mul l (fun a => (getH j a).nodeCount) (M j)
                fun a ha => by
                  have had : a ≤ d := (List.le_sum_of_mem ha).trans (by
                    have := (mem_posComps_spec b l hl).2.1; omega)
                  exact (hgetH_spec j a had).2.2.2
              exact hsum.trans (Nat.mul_le_mul_right (M j) hlen)
            have hsum_le := list_sum_le_length_mul (posComps b)
              (fun l => (mkMulList (l.map (getH j))).nodeCount) (d * M j + 1) hbound
            have hlen_le : (posComps b).length ≤ 2 ^ d :=
              (posComps_length_le b).trans (Nat.pow_le_pow_right two_pos hbd)
            have : (posComps b).length * (d * M j + 1) ≤ 2 ^ d * (d * M j + 1) :=
              Nat.mul_le_mul_right _ hlen_le
            omega
        set Msum : ℕ := (∑ j : Fin m, M j) + 1
        have hSForm_spec : ∀ b, 1 ≤ b → b ≤ d →
            IsHomogeneousFormula (SForm b) ∧
            (SForm b).polynomial =
              homogeneousComponent b (∑ j ∈ NZ.toFinset, truncLog (K := K) d
                ((c0 j)⁻¹ • (SPFormula.polynomial (args j) - C (c0 j)))) ∧
            (SForm b).productDepth ≤ 2 * Δ₀ + 1 ∧
            (SForm b).nodeCount ≤ 2 * (d + 1) * 2 ^ d * Msum := by
          intro b hb1 hbd
          refine ⟨?_, ?_, ?_, ?_⟩
          · refine isHomogeneousFormula_mkAddList (d := b) _ fun p hp => ?_
            rw [List.mem_map] at hp
            obtain ⟨j, hj, rfl⟩ := hp
            refine ⟨(hlogForm_spec j hj b hb1 hbd).1, ?_⟩
            rw [(hlogForm_spec j hj b hb1 hbd).2.1]
            exact homogeneousComponent_isHomogeneous b _
          · rw [polynomial_mkAddList, List.map_map, map_sum, ← List.sum_toFinset _ hNZ_nodup]
            refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
            simp only [Function.comp_def, map_one, one_mul]
            exact (hlogForm_spec j (List.mem_dedup.mp hj) b hb1 hbd).2.1
          · refine productDepth_mkAddList_le _ fun p hp => ?_
            rw [List.mem_map] at hp
            obtain ⟨j, hj, rfl⟩ := hp
            exact (hlogForm_spec j hj b hb1 hbd).2.2.1
          · rw [nodeCount_mkAddList, List.map_map]
            simp only [Function.comp_def]
            have hsum_le : (NZ.map fun j => (logForm j b).nodeCount).sum ≤
                (NZ.map fun j => 1 + 2 ^ d * (d * M j + 1)).sum := by
              suffices ∀ L : List (Fin m), (∀ j ∈ L, (logForm j b).nodeCount ≤
                  1 + 2 ^ d * (d * M j + 1)) →
                  (L.map fun j => (logForm j b).nodeCount).sum ≤
                    (L.map fun j => 1 + 2 ^ d * (d * M j + 1)).sum from
                this NZ fun j hj => (hlogForm_spec j hj b hb1 hbd).2.2.2
              intro L hL
              induction L with
              | nil => simp
              | cons x xs ihL =>
                simp only [List.map_cons, List.sum_cons]
                exact Nat.add_le_add (hL x (List.mem_cons_self ..))
                  (ihL fun y hy => hL y (List.mem_cons_of_mem _ hy))
            have hM_ge1 : ∀ j : Fin m, 1 ≤ M j := fun j =>
              Nat.mul_pos (Nat.pow_pos (by unfold homogFactor; positivity))
                (by cases args j <;> simp [Cslib.Circuits.Formula.nodeCount])
            have hterm_le : ∀ j : Fin m, 1 + 2 ^ d * (d * M j + 1) ≤ 2 * (d + 1) * 2 ^ d * M j := by
              intro j
              have h1 := hM_ge1 j
              have h2p : 1 ≤ 2 ^ d := Nat.two_pow_pos d
              calc 1 + 2 ^ d * (d * M j + 1)
                  ≤ 2 ^ d * M j + 2 ^ d * (d * M j + M j) :=
                    Nat.add_le_add (Nat.mul_pos h2p h1)
                      (Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 _))
                _ = 2 ^ d * ((d + 2) * M j) := by ring
                _ ≤ 2 ^ d * ((2 * (d + 1)) * M j) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
                _ = 2 * (d + 1) * 2 ^ d * M j := by ring
            have hsum2 : (NZ.map fun j => 1 + 2 ^ d * (d * M j + 1)).sum ≤
                2 * (d + 1) * 2 ^ d * ∑ j : Fin m, M j := by
              have h1 : (NZ.map fun j => 1 + 2 ^ d * (d * M j + 1)).sum ≤
                  (NZ.map fun j => 2 * (d + 1) * 2 ^ d * M j).sum := by
                suffices ∀ L : List (Fin m),
                    (L.map fun j => 1 + 2 ^ d * (d * M j + 1)).sum ≤
                      (L.map fun j => 2 * (d + 1) * 2 ^ d * M j).sum from this NZ
                intro L
                induction L with
                | nil => simp
                | cons x xs ihL =>
                  simp only [List.map_cons, List.sum_cons]
                  exact Nat.add_le_add (hterm_le x) ihL
              refine h1.trans ?_
              rw [← List.sum_toFinset _ hNZ_nodup, ← Finset.mul_sum]
              exact Nat.mul_le_mul_left _
                (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
            have hpos_coeff : 1 ≤ 2 * (d + 1) * 2 ^ d := Nat.mul_pos (by omega) (Nat.two_pow_pos d)
            dsimp only [Msum]
            calc (NZ.map fun j => (logForm j b).nodeCount).sum + 1
                ≤ 2 * (d + 1) * 2 ^ d * (∑ j : Fin m, M j) + 2 * (d + 1) * 2 ^ d :=
                  Nat.add_le_add (hsum_le.trans hsum2) hpos_coeff
              _ = 2 * (d + 1) * 2 ^ d * ((∑ j : Fin m, M j) + 1) := by ring
        refine ⟨Hfinal, fun b => ?_⟩
        by_cases hb0 : b.1 = 0
        · have hhc0_prod : homogeneousComponent 0 (SPFormula.mul args).polynomial =
              if Z.length = 0 then C Cprod else 0 := by
            rw [SPFormula.polynomial_mul]
            have hprod0 : ∀ s : Finset (Fin m),
                homogeneousComponent 0 (∏ j ∈ s, SPFormula.polynomial (args j)) =
                  C (∏ j ∈ s, c0 j) := by
              intro s
              induction s using Finset.induction_on with
              | empty =>
                simp only [Finset.prod_empty, map_one, homogeneousComponent_one_eq, ↓reduceIte]
              | insert a s ha ihs =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha, homogeneousComponent_zero_mul,
                  hhc0_eq a, ihs, map_mul]
            rw [hprod0 Finset.univ]
            split_ifs with hZ0
            · have hNZ_all : NZ.toFinset = Finset.univ := by
                ext j
                simp only [NZ, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                  decide_eq_true_eq, Finset.mem_univ, iff_true]
                intro hc
                have hjZ : j ∈ Z := List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hc⟩
                have : Z = [] := List.length_eq_zero_iff.mp hZ0
                rw [this] at hjZ
                exact List.not_mem_nil hjZ
              congr 1
              dsimp only [Cprod]
              rw [← hNZ_all, List.prod_toFinset _ hNZ_nodup]
            · obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hZ0)
              have hcj : c0 j = 0 := of_decide_eq_true (List.mem_filter.mp hj).2
              rw [Finset.prod_eq_zero (Finset.mem_univ j) hcj, map_zero]
          dsimp only [Hfinal]
          simp only [hb0, ↓reduceIte]
          split_ifs with hZ0
          · refine ⟨⟨⟨0, by rw [SPFormula.polynomial_const]; exact isHomogeneous_C _ _⟩,
                fun j => j.elim0⟩, ?_, by simp, ?_⟩
            · rw [SPFormula.polynomial_const, hhc0_prod]; simp only [hZ0, ↓reduceIte]
            · rw [SPFormula.nodeCount_const]
              exact Nat.mul_pos (Nat.pow_pos (by unfold homogFactor; positivity))
                (by rw [Cslib.Circuits.Formula.nodeCount_gate]; omega)
          · refine ⟨isHomogeneousFormula_zero, ?_, by simp, ?_⟩
            · rw [SPFormula.polynomial_zero, hhc0_prod]; simp only [hZ0, ↓reduceIte]
            · rw [SPFormula.nodeCount_zero]
              exact Nat.mul_pos (Nat.pow_pos (by unfold homogFactor; positivity))
                (by rw [Cslib.Circuits.Formula.nodeCount_gate]; omega)
        · have hb_pos : 1 ≤ b.1 := Nat.pos_of_ne_zero hb0
          have hb_le : b.1 ≤ d := Nat.lt_succ_iff.mp b.isLt
          dsimp only [Hfinal]
          simp only [hb0, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_⟩
          · refine isHomogeneousFormula_mkAddList (d := b.1) _ fun p hp => ?_
            simp only [termList, List.mem_flatMap, List.mem_range, List.mem_map] at hp
            obtain ⟨b₁, hb₁, lZ, hlZ, lNZ, hlNZ, rfl⟩ := hp
            obtain ⟨hlZ_len, hlZ_pos, hlZ_sum⟩ := mem_fixedLenComps_spec Z.length b₁ lZ hlZ
            obtain ⟨hlNZ_pos, hlNZ_sum, _⟩ := mem_posComps_spec (b.1 - b₁) lNZ hlNZ
            have hzip_hom : ∀ F ∈ List.zipWith getH Z lZ,
                IsHomogeneousFormula F ∧ ∃ a, F.polynomial.IsHomogeneous a := by
              intro F hF
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hF
              rw [List.length_zipWith, hlZ_len, min_self] at hi
              rw [List.getElem_zipWith]
              have ha_mem : lZ[i]'(hlZ_len ▸ hi) ∈ lZ := List.getElem_mem _
              have had : lZ[i]'(hlZ_len ▸ hi) ≤ d :=
                (List.le_sum_of_mem ha_mem).trans (by omega)
              refine ⟨(hgetH_spec _ _ had).1, lZ[i]'(hlZ_len ▸ hi), ?_⟩
              rw [(hgetH_spec _ _ had).2.1]
              exact homogeneousComponent_isHomogeneous _ _
            have hS_hom : ∀ F ∈ lNZ.map SForm,
                IsHomogeneousFormula F ∧ ∃ a, F.polynomial.IsHomogeneous a := by
              intro F hF
              rw [List.mem_map] at hF
              obtain ⟨c, hc, rfl⟩ := hF
              have hc1 : 1 ≤ c := hlNZ_pos c hc
              have hcd : c ≤ d := (List.le_sum_of_mem hc).trans (by omega)
              refine ⟨(hSForm_spec c hc1 hcd).1, c, ?_⟩
              rw [(hSForm_spec c hc1 hcd).2.1]
              exact homogeneousComponent_isHomogeneous _ _
            refine ⟨isHomogeneousFormula_mkMulList _ (fun F hF => by
                rcases List.mem_append.mp hF with hF | hF
                · exact hzip_hom F hF
                · exact hS_hom F hF), ?_⟩
            rw [polynomial_mkMulList, List.map_append, List.prod_append]
            have h1 :
                ((List.zipWith getH Z lZ).map SPFormula.polynomial).prod.IsHomogeneous b₁ := by
              rw [← hlZ_sum]
              suffices ∀ (L₁ : List (Fin m)) (L₂ : List ℕ), L₂.length = L₁.length →
                  (∀ a ∈ L₂, a ≤ d) →
                  ((List.zipWith getH L₁ L₂).map SPFormula.polynomial).prod.IsHomogeneous L₂.sum
                from this Z lZ hlZ_len fun a ha => (List.le_sum_of_mem ha).trans (by omega)
              intro L₁
              induction L₁ with
              | nil =>
                intro L₂ hlen _
                cases L₂ with
                | nil => simp [isHomogeneous_one]
                | cons _ _ => simp at hlen
              | cons j js ihZ =>
                intro L₂ hlen hbd
                cases L₂ with
                | nil => simp at hlen
                | cons a as =>
                  simp only [List.zipWith_cons_cons, List.map_cons, List.prod_cons, List.sum_cons]
                  have had := hbd a (List.mem_cons_self ..)
                  have ha_hom : (getH j a).polynomial.IsHomogeneous a := by
                    rw [(hgetH_spec j a had).2.1]; exact homogeneousComponent_isHomogeneous a _
                  exact ha_hom.mul (ihZ as (by simpa using hlen)
                    fun x hx => hbd x (List.mem_cons_of_mem _ hx))
            have h2 : ((lNZ.map SForm).map SPFormula.polynomial).prod.IsHomogeneous (b.1 - b₁) := by
              rw [← hlNZ_sum]
              suffices ∀ L : List ℕ, (∀ a ∈ L, 1 ≤ a ∧ a ≤ d) →
                  ((L.map SForm).map SPFormula.polynomial).prod.IsHomogeneous L.sum from
                this lNZ fun a ha => ⟨hlNZ_pos a ha, (List.le_sum_of_mem ha).trans (by omega)⟩
              intro L hbd
              induction L with
              | nil => simp [isHomogeneous_one]
              | cons a as iha =>
                simp only [List.map_cons, List.prod_cons, List.sum_cons]
                have ha := hbd a (List.mem_cons_self ..)
                have ha_hom : (SForm a).polynomial.IsHomogeneous a := by
                  rw [(hSForm_spec a ha.1 ha.2).2.1]; exact homogeneousComponent_isHomogeneous a _
                exact ha_hom.mul (iha fun x hx => hbd x (List.mem_cons_of_mem _ hx))
            have hadd : b₁ + (b.1 - b₁) = b.1 := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hb₁)
            rw [← hadd]
            exact h1.mul h2
          · rw [SPFormula.polynomial_mul]
            have hpart_fin : Finset.univ = Z.toFinset ∪ NZ.toFinset := by
              ext j
              simp only [Finset.mem_univ, Finset.mem_union, List.mem_toFinset, Z, NZ,
                List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, true_iff]
              exact em (c0 j = 0)
            have hdisj_fin : Disjoint Z.toFinset NZ.toFinset := by
              rw [Finset.disjoint_left]
              intro j hjZ hjNZ
              have h1 : c0 j = 0 :=
                of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hjZ)).2
              have h2 : c0 j ≠ 0 :=
                of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hjNZ)).2
              exact h2 h1
            have hprod_split : ∏ j : Fin m, SPFormula.polynomial (args j) =
                C Cprod * ((∏ j ∈ Z.toFinset, SPFormula.polynomial (args j)) *
                  ∏ j ∈ NZ.toFinset, (1 +
                    (c0 j)⁻¹ • (SPFormula.polynomial (args j) - C (c0 j)))) := by
              have h1 : ∏ j : Fin m, SPFormula.polynomial (args j) =
                  (∏ j ∈ Z.toFinset, SPFormula.polynomial (args j)) *
                    ∏ j ∈ NZ.toFinset, SPFormula.polynomial (args j) := by
                rw [hpart_fin, Finset.prod_union hdisj_fin]
              have hNZ_fac : ∏ j ∈ NZ.toFinset, SPFormula.polynomial (args j) =
                  C Cprod * ∏ j ∈ NZ.toFinset,
                    (1 + (c0 j)⁻¹ • (SPFormula.polynomial (args j) - C (c0 j))) := by
                have hCprod_eq :
                    (C Cprod : MvPolynomial (Fin N) K) = ∏ j ∈ NZ.toFinset, C (c0 j) := by
                  dsimp only [Cprod]
                  rw [← map_prod, ← List.prod_toFinset _ hNZ_nodup]
                rw [hCprod_eq, ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun j hj => ?_
                have hne : c0 j ≠ 0 :=
                  of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
                rw [smul_eq_C_mul, mul_add, mul_one, ← mul_assoc, ← map_mul,
                  mul_inv_cancel₀ hne, map_one, one_mul, add_sub_cancel]
              rw [h1, hNZ_fac]
              ring
            rw [hprod_split, ← smul_eq_C_mul, map_smul, smul_eq_C_mul, homogeneousComponent_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
                homogeneousComponent i (∏ u ∈ Z.toFinset, SPFormula.polynomial (args u)) *
                  homogeneousComponent j (∏ u ∈ NZ.toFinset,
                    (1 + (c0 u)⁻¹ • (SPFormula.polynomial (args u) - C (c0 u)))))]
            rw [polynomial_mkAddList]
            dsimp only [termList]
            rw [List.map_flatMap, list_sum_flatMap_eq]
            have hrange_sum :
                C Cprod * ∑ b₁ ∈ Finset.range (b.1 + 1),
                  homogeneousComponent b₁ (∏ j ∈ Z.toFinset, SPFormula.polynomial (args j)) *
                  homogeneousComponent (b.1 - b₁) (∏ j ∈ NZ.toFinset,
                    (1 + (c0 j)⁻¹ • (SPFormula.polynomial (args j) - C (c0 j)))) =
                ((List.range (b.1 + 1)).map fun b₁ =>
                  C Cprod * (homogeneousComponent b₁ (∏ j ∈ Z.toFinset,
                    SPFormula.polynomial (args j)) *
                    homogeneousComponent (b.1 - b₁) (∏ j ∈ NZ.toFinset,
                      (1 + (c0 j)⁻¹ • (SPFormula.polynomial (args j) - C (c0 j)))))).sum := by
              rw [Finset.mul_sum, ← list_sum_map_range_eq_finset_sum]
            rw [hrange_sum]
            congr 1
            refine List.map_congr_left fun b₁ hb₁ => ?_
            have hb₁_le : b₁ ≤ b.1 := Nat.lt_succ_iff.mp (List.mem_range.mp hb₁)
            have hZ_comp : homogeneousComponent b₁ (∏ j ∈ Z.toFinset,
              SPFormula.polynomial (args j)) =
                ((fixedLenComps Z.length b₁).map fun lZ =>
                  ((List.zipWith getH Z lZ).map SPFormula.polynomial).prod).sum := by
              rw [List.prod_toFinset _ hZ_nodup, homogeneousComponent_list_prod_eq_fixedLenComps]
              · rw [List.length_map]
                congr 1
                refine List.map_congr_left fun lZ hlZ => ?_
                obtain ⟨hlZ_len, _, hlZ_sum⟩ := mem_fixedLenComps_spec Z.length b₁ lZ hlZ
                congr 1
                suffices ∀ (L₁ : List (Fin m)) (L₂ : List ℕ), L₂.length = L₁.length →
                    (∀ a ∈ L₂, a ≤ d) →
                    List.zipWith (fun p a => homogeneousComponent a p)
                      (L₁.map fun j => SPFormula.polynomial (args j)) L₂ =
                      (List.zipWith getH L₁ L₂).map SPFormula.polynomial from
                  this Z lZ hlZ_len fun a ha => (List.le_sum_of_mem ha).trans (by omega)
                intro L₁
                induction L₁ with
                | nil =>
                  intro L₂ hlen _
                  cases L₂ <;> simp at hlen ⊢
                | cons j js ihZ =>
                  intro L₂ hlen hbd
                  cases L₂ with
                  | nil => simp at hlen
                  | cons a as =>
                    simp only [List.map_cons, List.zipWith_cons_cons]
                    congr 1
                    · exact (hgetH_spec j a (hbd a (List.mem_cons_self ..))).2.1.symm
                    · exact ihZ as (by simpa using hlen)
                        fun x hx => hbd x (List.mem_cons_of_mem _ hx)
              · intro p hp
                rw [List.mem_map] at hp
                obtain ⟨j, hj, rfl⟩ := hp
                have hc : c0 j = 0 := of_decide_eq_true (List.mem_filter.mp hj).2
                rw [hhc0_eq j, hc, map_zero]
            have hNZ_comp : homogeneousComponent (b.1 - b₁) (∏ j ∈ NZ.toFinset,
                  (1 + (c0 j)⁻¹ • (SPFormula.polynomial (args j) - C (c0 j)))) =
                ((posComps (b.1 - b₁)).map fun lNZ =>
                  C ((lNZ.length.factorial : ℕ) : K)⁻¹ *
                    ((lNZ.map SForm).map SPFormula.polynomial).prod).sum := by
              have h0_nz : ∀ j ∈ NZ.toFinset,
                  homogeneousComponent 0 ((c0 j)⁻¹ • (SPFormula.polynomial (args j) - C (c0 j))) =
                    0 := by
                intro j _
                rw [map_smul, map_sub, hhc0_eq j]
                have hCself : homogeneousComponent 0 (C (c0 j) : MvPolynomial (Fin N) K) =
                  C (c0 j) := by
                  ext e; rw [coeff_homogeneousComponent, coeff_C]
                  by_cases he : e = 0
                  · subst he; simp
                  · have hdeg : e.degree ≠ 0 := by
                      intro h0; apply he; ext i
                      have hle : e i ≤ e.degree := by
                        change e i ≤ ∑ u ∈ e.support, e u
                        by_cases hi : i ∈ e.support
                        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
                        · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
                      change e i = 0; omega
                    simp [Ne.symm he, hdeg]
                rw [hCself, sub_self, smul_zero]
              rw [homogeneousComponent_prod_one_add hchar NZ.toFinset _ h0_nz (b.1 - b₁) (by omega)]
              set S_poly := ∑ j ∈ NZ.toFinset, truncLog (K := K) d
                ((c0 j)⁻¹ • (SPFormula.polynomial (args j) - C (c0 j)))
              let fS (a : ℕ) : MvPolynomial (Fin N) K := homogeneousComponent a S_poly
              have hS0 : homogeneousComponent 0 S_poly = 0 := by
                dsimp only [S_poly]
                rw [map_sum]
                refine Finset.sum_eq_zero fun j hj => ?_
                rw [truncLog_eq_sum]
                rw [map_sum]
                refine Finset.sum_eq_zero fun r hr => ?_
                rw [map_smul, homogeneousComponent_pow_eq_zero_of_lt (h0_nz j hj) r 0
                  (Finset.mem_Icc.mp hr).1, smul_zero]
              set S_trunc := ∑ a ∈ Finset.Icc 1 d, fS a
              have hpow_same : ∀ r, homogeneousComponent (b.1 - b₁) (S_poly ^ r) =
                  homogeneousComponent (b.1 - b₁) (S_trunc ^ r) := by
                have hdiff : ∀ a ≤ d, homogeneousComponent a S_poly =
                  homogeneousComponent a S_trunc := by
                  intro a ha
                  by_cases ha1 : 1 ≤ a
                  · have htr : homogeneousComponent a S_trunc =
                        ∑ r ∈ Finset.Icc 1 d, homogeneousComponent a (fS r) := by
                      dsimp only [S_trunc]; exact map_sum ..
                    rw [htr, Finset.sum_eq_single a]
                    · symm
                      ext e; rw [coeff_homogeneousComponent]
                      split_ifs with he
                      · rfl
                      · by_contra hne
                        exact he (by simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using
                          homogeneousComponent_isHomogeneous a S_poly (Ne.symm hne))
                    · intro r _ hne
                      exact homogeneousComponent_eq_zero' a (fS r) fun e he => by
                        have he_deg : e.degree = r := by
                          simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using
                            homogeneousComponent_isHomogeneous r S_poly (mem_support_iff.mp he)
                        omega
                    · intro h; exact absurd (Finset.mem_Icc.mpr ⟨ha1, ha⟩) h
                  · have ha0 : a = 0 := by omega
                    subst ha0; rw [hS0]
                    dsimp only [S_trunc]
                    rw [map_sum]; symm
                    refine Finset.sum_eq_zero fun r hr => ?_
                    have hr1 := (Finset.mem_Icc.mp hr).1
                    exact homogeneousComponent_eq_zero' 0 (fS r) fun e he => by
                      have he_deg : e.degree = r := by
                        simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using
                          homogeneousComponent_isHomogeneous r S_poly (mem_support_iff.mp he)
                      omega
                intro r
                suffices ∀ k ≤ d, homogeneousComponent k (S_poly ^ r) =
                    homogeneousComponent k (S_trunc ^ r) from this (b.1 - b₁) (by omega)
                induction r with
                | zero => intro _ _; rfl
                | succ r ihr =>
                  intro k hk
                  rw [pow_succ, pow_succ, homogeneousComponent_mul, homogeneousComponent_mul]
                  refine Finset.sum_congr rfl fun x hx => ?_
                  have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
                  rw [ihr x.1 (by omega), hdiff x.2 (by omega)]
              have hexp_eq : homogeneousComponent (b.1 - b₁) (truncExp (K := K) d S_poly) =
                  homogeneousComponent (b.1 - b₁) (truncExp (K := K) d S_trunc) := by
                rw [truncExp_eq_sum, truncExp_eq_sum]
                rw [map_sum, map_sum]
                refine Finset.sum_congr rfl fun r _ => by rw [map_smul, map_smul, hpow_same r]
              rw [hexp_eq, truncExp_eq_sum, homogeneousComponent_poly_of_sum_eq_posComps
                (fun r => ((r.factorial : ℕ) : K)⁻¹) fS
                (fun a _ => homogeneousComponent_isHomogeneous a S_poly) (by omega)]
              congr 1
              refine List.map_congr_left fun lNZ hlNZ => ?_
              obtain ⟨hpos, hsum, _⟩ := mem_posComps_spec (b.1 - b₁) lNZ hlNZ
              congr 1
              rw [List.map_map]
              congr 1
              refine List.map_congr_left fun a ha => ?_
              have ha1 : 1 ≤ a := hpos a ha
              have had : a ≤ d := (List.le_sum_of_mem ha).trans (by omega)
              exact (hSForm_spec a ha1 had).2.1.symm
            rw [hZ_comp, hNZ_comp]
            simp only [Function.comp_def, List.map_flatMap, List.map_map, list_sum_flatMap_eq]
            have hdist : ∀ (L₁ : List (List ℕ)) (L₂ : List (List ℕ))
                (A : List ℕ → MvPolynomial (Fin N) K) (B : List ℕ → MvPolynomial (Fin N) K),
                C Cprod * ((L₁.map A).sum * (L₂.map B).sum) =
                (L₁.map fun l₁ => (L₂.map fun l₂ => C Cprod * (A l₁ * B l₂)).sum).sum := by
              intro L₁ L₂ A B
              induction L₁ with
              | nil => simp
              | cons l₁ ls ihL₁ =>
                simp only [List.map_cons, List.sum_cons, add_mul, mul_add]
                rw [ihL₁]
                clear ihL₁
                congr 1
                induction L₂ with
                | nil => simp
                | cons l₂ ls₂ ihL₂ =>
                  simp only [List.map_cons, List.sum_cons]
                  rw [← ihL₂]
                  ring
            rw [hdist]
            congr 1
            refine List.map_congr_left fun lZ _ => ?_
            congr 1
            refine List.map_congr_left fun lNZ _ => ?_
            simp only [polynomial_mkMulList, List.map_append, List.prod_append, List.map_map,
              Function.comp_def, map_mul]
            ring
          · rw [hpd_mul]
            refine productDepth_mkAddList_le _ fun p hp => ?_
            simp only [termList, List.mem_flatMap, List.mem_range, List.mem_map] at hp
            obtain ⟨b₁, hb₁, lZ, hlZ, lNZ, hlNZ, rfl⟩ := hp
            obtain ⟨hlZ_len, _, hlZ_sum⟩ := mem_fixedLenComps_spec Z.length b₁ lZ hlZ
            obtain ⟨hlNZ_pos, hlNZ_sum, _⟩ := mem_posComps_spec (b.1 - b₁) lNZ hlNZ
            have hle : (mkMulList (List.zipWith getH Z lZ ++ lNZ.map SForm)).productDepth ≤
                (2 * Δ₀ + 1) + 1 := by
              refine productDepth_mkMulList_le _ fun F hF => ?_
              rcases List.mem_append.mp hF with hF | hF
              · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hF
                rw [List.length_zipWith, hlZ_len, min_self] at hi
                rw [List.getElem_zipWith]
                have had : lZ[i]'(hlZ_len ▸ hi) ≤ d :=
                  (List.le_sum_of_mem (List.getElem_mem _)).trans (by omega)
                exact (hgetH_spec _ _ had).2.2.1.trans (Nat.le_succ _)
              · rw [List.mem_map] at hF
                obtain ⟨c, hc, rfl⟩ := hF
                exact (hSForm_spec c (hlNZ_pos c hc)
                  ((List.le_sum_of_mem hc).trans (by omega))).2.2.1
            omega
          · rw [hpd_mul, Cslib.Circuits.Formula.nodeCount_gate, nodeCount_mkAddList]
            have hMsum_le : Msum ≤
              (homogFactor d) ^ Δ₀ * ((∑ j : Fin m, (args j).nodeCount) + 1) := by
              dsimp only [Msum, M]
              rw [← Finset.mul_sum, mul_add, mul_one]
              exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by unfold homogFactor; positivity)) _
            have hterm_nc : ∀ p ∈ termList b.1,
                p.2.nodeCount ≤ 2 * (d + 1) ^ 2 * 2 ^ d * Msum + 1 := by
              intro p hp
              simp only [termList, List.mem_flatMap, List.mem_range, List.mem_map] at hp
              obtain ⟨b₁, hb₁, lZ, hlZ, lNZ, hlNZ, rfl⟩ := hp
              obtain ⟨hlZ_len, _, hlZ_sum⟩ := mem_fixedLenComps_spec Z.length b₁ lZ hlZ
              obtain ⟨hlNZ_pos, hlNZ_sum, hlNZ_len⟩ := mem_posComps_spec (b.1 - b₁) lNZ hlNZ
              rw [nodeCount_mkMulList, List.map_append, List.sum_append]
              refine Nat.add_le_add_right ?_ 1
              have hlen_zip : (List.zipWith getH Z lZ).length = Z.length := by
                rw [List.length_zipWith, hlZ_len, min_self]
              have hzip_le : ((List.zipWith getH Z lZ).map Cslib.Circuits.Formula.nodeCount).sum ≤
                  Z.length * Msum := by
                refine (list_sum_le_length_mul (List.zipWith getH Z lZ)
                  Cslib.Circuits.Formula.nodeCount Msum fun F hF => ?_).trans_eq (by rw [hlen_zip])
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hF
                rw [hlen_zip] at hi
                rw [List.getElem_zipWith]
                have had : lZ[i]'(hlZ_len ▸ hi) ≤ d :=
                  (List.le_sum_of_mem (List.getElem_mem _)).trans (by omega)
                have h1 := (hgetH_spec Z[i] _ had).2.2.2
                have h2 : M Z[i] ≤ ∑ j : Fin m, M j :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
                dsimp only [Msum]; omega
              have hS_le : ((lNZ.map SForm).map Cslib.Circuits.Formula.nodeCount).sum ≤
                  lNZ.length * (2 * (d + 1) * 2 ^ d * Msum) := by
                rw [List.map_map]
                exact list_sum_le_length_mul lNZ (fun c => (SForm c).nodeCount) _ fun c hc =>
                  (hSForm_spec c (hlNZ_pos c hc) ((List.le_sum_of_mem hc).trans (by omega))).2.2.2
              have hZ_M : Z.length * Msum ≤ 2 * (d + 1) * 2 ^ d * Msum := by
                have h1 : Z.length ≤ 2 * (d + 1) * 2 ^ d := by
                  have h2p : 1 ≤ 2 ^ d := Nat.two_pow_pos d
                  have : d ≤ 2 * (d + 1) * 2 ^ d := by
                    calc d ≤ 2 * (d + 1) := by omega
                      _ ≤ 2 * (d + 1) * 2 ^ d := Nat.le_mul_of_pos_right _ h2p
                  omega
                exact Nat.mul_le_mul_right Msum h1
              have hNZ_d : lNZ.length ≤ d := hlNZ_len.trans (by omega)
              have hsum_comb :
                  Z.length * Msum + lNZ.length * (2 * (d + 1) * 2 ^ d * Msum) ≤
                  2 * (d + 1) ^ 2 * 2 ^ d * Msum := by
                have h1 : lNZ.length * (2 * (d + 1) * 2 ^ d * Msum) ≤
                    d * (2 * (d + 1) * 2 ^ d * Msum) := Nat.mul_le_mul_right _ hNZ_d
                have h2 : 2 * (d + 1) * 2 ^ d * Msum + d * (2 * (d + 1) * 2 ^ d * Msum) =
                    2 * (d + 1) ^ 2 * 2 ^ d * Msum := by ring
                omega
              omega
            have hlen_terms : (termList b.1).length ≤ (d + 1) * 2 ^ d := by
              dsimp only [termList]
              rw [List.length_flatMap]
              have hinner : ∀ b₁ ∈ List.range (b.1 + 1),
                  ((fixedLenComps Z.length b₁).flatMap fun lZ =>
                    (posComps (b.1 - b₁)).map fun lNZ =>
                      (Cprod * ((lNZ.length.factorial : ℕ) : K)⁻¹,
                        mkMulList (List.zipWith getH Z lZ ++ lNZ.map SForm))).length ≤ 2 ^ d := by
                intro b₁ hb₁
                have hb₁_le : b₁ ≤ b.1 := Nat.lt_succ_iff.mp (List.mem_range.mp hb₁)
                rw [List.length_flatMap]
                have h1 := list_sum_le_length_mul (fixedLenComps Z.length b₁)
                  (fun lZ => ((posComps (b.1 - b₁)).map fun lNZ =>
                    (Cprod * ((lNZ.length.factorial : ℕ) : K)⁻¹,
                      mkMulList (List.zipWith getH Z lZ ++ lNZ.map SForm))).length)
                  (2 ^ (b.1 - b₁)) (fun _ _ => by rw [List.length_map]; exact posComps_length_le _)
                calc _ ≤ (fixedLenComps Z.length b₁).length * 2 ^ (b.1 - b₁) := h1
                  _ ≤ 2 ^ b₁ * 2 ^ (b.1 - b₁) :=
                      Nat.mul_le_mul_right _ (fixedLenComps_length_le Z.length b₁)
                  _ = 2 ^ b.1 := by rw [← pow_add, Nat.add_sub_of_le hb₁_le]
                  _ ≤ 2 ^ d := Nat.pow_le_pow_right two_pos hb_le
              calc _ ≤ (List.range (b.1 + 1)).length * 2 ^ d :=
                    list_sum_le_length_mul (List.range (b.1 + 1)) _ (2 ^ d) hinner
                _ = (b.1 + 1) * 2 ^ d := by simp
                _ ≤ (d + 1) * 2 ^ d := Nat.mul_le_mul_right _ (Nat.add_le_add_right hb_le 1)
            have htotal := list_sum_le_length_mul (termList b.1) (fun p => p.2.nodeCount)
              (2 * (d + 1) ^ 2 * 2 ^ d * Msum + 1) hterm_nc
            have hbound_Msum :
                ((termList b.1).map fun p => p.2.nodeCount).sum + 1 ≤ homogFactor d * Msum := by
              have hMsum_pos : 1 ≤ Msum := by dsimp only [Msum]; omega
              have h4 : 2 ^ d * 2 ^ d = 4 ^ d := by rw [← mul_pow]; norm_num
              have hcalc : (d + 1) * 2 ^ d * (2 * (d + 1) ^ 2 * 2 ^ d * Msum + 1) + 1 ≤
                  homogFactor d * Msum := by
                unfold homogFactor
                have h2d_pos : 1 ≤ 2 ^ d := Nat.two_pow_pos d
                have hstep1 : (d + 1) * 2 ^ d * (2 * (d + 1) ^ 2 * 2 ^ d * Msum + 1) + 1 ≤
                    (d + 1) * 2 ^ d * (3 * (d + 1) ^ 2 * 2 ^ d * Msum) + 1 := by
                  have h1 : 1 ≤ (d + 1) ^ 2 * 2 ^ d * Msum :=
                    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) h2d_pos) hMsum_pos
                  have h2 : 2 * (d + 1) ^ 2 * 2 ^ d * Msum + 1 ≤
                      3 * (d + 1) ^ 2 * 2 ^ d * Msum := by
                    calc 2 * (d + 1) ^ 2 * 2 ^ d * Msum + 1
                        ≤ 2 * (d + 1) ^ 2 * 2 ^ d * Msum + (d + 1) ^ 2 * 2 ^ d * Msum :=
                          Nat.add_le_add_left h1 _
                      _ = 3 * (d + 1) ^ 2 * 2 ^ d * Msum := by ring
                  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) 1
                have hstep2 : (d + 1) * 2 ^ d * (3 * (d + 1) ^ 2 * 2 ^ d * Msum) =
                    3 * (d + 1) ^ 3 * 4 ^ d * Msum := by
                  calc (d + 1) * 2 ^ d * (3 * (d + 1) ^ 2 * 2 ^ d * Msum)
                      = 3 * (d + 1) ^ 3 * (2 ^ d * 2 ^ d) * Msum := by ring
                    _ = 3 * (d + 1) ^ 3 * 4 ^ d * Msum := by rw [h4]
                have hstep3 : 3 * (d + 1) ^ 3 * 4 ^ d * Msum + 1 ≤
                    16 * (d + 2) ^ 3 * 4 ^ d * Msum := by
                  have hcube : (d + 1) ^ 3 ≤ (d + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
                  have h4pos : 1 ≤ 4 ^ d := Nat.one_le_pow d 4 (by omega)
                  have h1 : 1 ≤ (d + 2) ^ 3 * 4 ^ d * Msum :=
                    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) h4pos) hMsum_pos
                  calc 3 * (d + 1) ^ 3 * 4 ^ d * Msum + 1
                      ≤ 3 * (d + 2) ^ 3 * 4 ^ d * Msum + (d + 2) ^ 3 * 4 ^ d * Msum :=
                        Nat.add_le_add
                          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                            (Nat.mul_le_mul_left 3 hcube))) h1
                    _ = 4 * ((d + 2) ^ 3 * 4 ^ d * Msum) := by ring
                    _ ≤ 16 * ((d + 2) ^ 3 * 4 ^ d * Msum) :=
                        Nat.mul_le_mul_right _ (by omega)
                    _ = 16 * (d + 2) ^ 3 * 4 ^ d * Msum := by ring
                omega
              calc ((termList b.1).map fun p => p.2.nodeCount).sum + 1
                  ≤ (termList b.1).length * (2 * (d + 1) ^ 2 * 2 ^ d * Msum + 1) + 1 :=
                    Nat.add_le_add_right htotal 1
                _ ≤ (d + 1) * 2 ^ d * (2 * (d + 1) ^ 2 * 2 ^ d * Msum + 1) + 1 :=
                    Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen_terms) 1
                _ ≤ homogFactor d * Msum := hcalc
            calc ((termList b.1).map fun p => p.2.nodeCount).sum + 1
                ≤ homogFactor d * Msum := hbound_Msum
              _ ≤ homogFactor d *
                    ((homogFactor d) ^ Δ₀ * ((∑ j : Fin m, (args j).nodeCount) + 1)) :=
                  Nat.mul_le_mul_left _ hMsum_le
              _ = (homogFactor d) ^ (Δ₀ + 1) * ((∑ j : Fin m, (args j).nodeCount) + 1) := by
                  rw [pow_succ']; ring

/-- **Circuit Homogenization (LST Lemma 11, circuit form)** (`sec_low_depth_lb.tex:316-329`):
over any field `K` with `ringChar K = 0 ∨ d < ringChar K`, any simple circuit `C : SPCircuit K N`
computing a homogeneous polynomial of degree `d` can be converted to a homogeneous formula
`F : SPFormula K N` with `F.polynomial = C.polynomial`, `F.productDepth ≤ 2 * C.productDepth`, and
`F.nodeCount ≤ (homogFactor d) ^ C.productDepth * (C.size + N + 1) ^ (2 * C.productDepth + 1)`. -/
theorem homogenizeSPCircuit {N d : ℕ} (hchar : ringChar K = 0 ∨ d < ringChar K)
    (C : SPCircuit K N) (hsimple : C.IsSimple) (hhom : C.polynomial.IsHomogeneous d) :
    ∃ F : SPFormula K N,
      IsHomogeneousFormula F ∧
      F.polynomial = C.polynomial ∧
      F.productDepth ≤ 2 * C.productDepth ∧
      F.nodeCount ≤
        (homogFactor d) ^ C.productDepth * (C.size + N + 1) ^ (2 * C.productDepth + 1) := by
  obtain ⟨H, hH⟩ := homogenizeSPFormula hchar C.toSPFormula
  let F := H ⟨d, Nat.lt_succ_self d⟩
  obtain ⟨hF_hom, hF_poly, hF_pd, hF_nc⟩ := hH ⟨d, Nat.lt_succ_self d⟩
  have hhc_self : homogeneousComponent d C.polynomial = C.polynomial := by
    ext m
    rw [coeff_homogeneousComponent]
    split_ifs with hm
    · rfl
    · by_contra hne
      exact hm (by simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hhom (Ne.symm hne))
  have hpd_unf := C.productDepth_toSPFormula_le
  have hnc_unf := C.nodeCount_toSPFormula_le hsimple
  refine ⟨F, hF_hom, ?_, ?_, ?_⟩
  · rw [hF_poly, SPCircuit.polynomial_toSPFormula, hhc_self]
  · exact hF_pd.trans (Nat.mul_le_mul_left 2 hpd_unf)
  · calc F.nodeCount
        ≤ (homogFactor d) ^ C.toSPFormula.productDepth * C.toSPFormula.nodeCount := hF_nc
      _ ≤ (homogFactor d) ^ C.productDepth * (C.size + N + 1) ^ (2 * C.productDepth + 1) :=
          Nat.mul_le_mul
            (Nat.pow_le_pow_right (by unfold homogFactor; positivity) hpd_unf) hnc_unf

end Homogenization

end Papers.arxiv_2211_07691
