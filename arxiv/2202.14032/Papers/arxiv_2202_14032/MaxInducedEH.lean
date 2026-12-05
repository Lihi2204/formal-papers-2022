module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Dubroff, António Girão, Eoin
   Hurley, Corrine Yap, "Tower Gaps in Multicolour Ramsey Numbers", arXiv:2202.14032 (v2),
   https://arxiv.org/abs/2202.14032, DOI: https://doi.org/10.1017/fms.2023.89. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2202_14032.MaxInducedSplit

/-!
# Max-Induced Erdős–Hajnal Characterization (`arXiv:2202.14032v2`, §2.1)

Formalizes Theorem `thm:indEHfam` and Corollary `cor: maxEH` of Dubroff–Girão–Hurley–Yap
(`arXiv:2202.14032v2`) on max-induced monotonic subsequences and permutation pattern avoidance:

* Theorem `thm:indEHfam` (`maxInduced_dichotomy`, `hasMaxInducedEH_iff_exists_left_right`,
  `hasMaxInducedEH_iff_exists_132_231_avoiding`): a finite family of patterns has the max-induced
  Erdős–Hajnal property iff it contains a `132`-avoiding permutation pattern and a `231`-avoiding
  permutation pattern.
* Corollary `cor: maxEH` (`hasUniqueLocalMin_iff_avoidsPattern_132_231`,
  `perm_hasMaxInducedEHWith_of_hasUniqueLocalMin`, `perm_hasMaxInducedEH_iff_hasUniqueLocalMin`,
  `perm_hasMaxInducedEHWith_of_avoidsPattern_132_231`,
  `perm_hasMaxInducedEH_iff_avoidsPattern_132_231`): a permutation has the max-induced
  Erdős–Hajnal property (with exponent `16 ^ (-m)`) iff it has a unique local minimum, equivalently
  iff it is `{132, 231}`-avoiding.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2202_14032

open Finset

/-! ### 4. Theorem `thm:indEHfam`: Quantitative Dichotomy and Family Characterization -/

private lemma dichotomy_master_ineqs {t n : ℕ} (ht : 6 ≤ t)
    (hn : 2 < (n : ℝ) ^ ((4 : ℝ) ^ (-(t : ℤ)))) :
    let ε : ℝ := (4 : ℝ) ^ (-(t : ℤ))
    let X : ℝ := (n : ℝ) ^ ε
    let Y : ℝ := (n : ℝ) ^ ((1 - ε) / 2)
    let Z : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
    0 < ε ∧ ε ≤ 1 / 4096 ∧ 1 ≤ (n : ℝ) ∧
    16 < Z ∧ 16 * X ^ 2 * Z < Y ∧ Y ^ 2 = (n : ℝ) ^ (1 - ε) := by
  intro ε X Y Z
  have hεpos : 0 < ε := zpow_pos (by norm_num) _
  have hεle : ε ≤ 1 / 4096 := by
    have h1 : (-(t : ℤ)) ≤ (-6 : ℤ) := by omega
    calc (4 : ℝ) ^ (-(t : ℤ)) ≤ (4 : ℝ) ^ (-6 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) h1
      _ = 1 / 4096 := by norm_num
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hn0 : n = 0 := by
      have : n < 1 := by exact_mod_cast hlt
      omega
    subst hn0
    rw [Nat.cast_zero, Real.zero_rpow (ne_of_gt hεpos)] at hn
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hX4 : 16 < (n : ℝ) ^ (4 * ε) := by
    have heq : (n : ℝ) ^ (4 * ε) = X ^ 4 := by
      rw [show (4 * ε : ℝ) = ε * 4 by ring, Real.rpow_mul hn_pos.le]
      norm_cast
    rw [heq]
    have h2 : (2 : ℝ) ^ 4 < X ^ 4 := pow_lt_pow_left₀ hn (by norm_num) (by norm_num)
    norm_num at h2
    exact h2
  have hZ : 16 < Z := by
    have hle : (n : ℝ) ^ (4 * ε) ≤ Z :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    linarith
  have hY : 16 * X ^ 2 * Z < Y := by
    have hsplit : Y = (n : ℝ) ^ ((1 : ℝ) / 4 - 5 * ε / 2) * (X ^ 2 * Z) := by
      have hX2 : X ^ 2 = (n : ℝ) ^ (2 * ε) := by
        rw [show (2 * ε : ℝ) = ε * 2 by ring, Real.rpow_mul hn_pos.le]
        norm_cast
      dsimp only [Y, Z]
      rw [hX2, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      congr 1; ring
    have hpow : (n : ℝ) ^ (4 * ε) ≤ (n : ℝ) ^ ((1 : ℝ) / 4 - 5 * ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hXZpos : 0 < X ^ 2 * Z := by positivity
    rw [hsplit]
    nlinarith
  have hY2 : Y ^ 2 = (n : ℝ) ^ (1 - ε) := by
    rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hn_pos.le]
    congr 1; push_cast; ring
  exact ⟨hεpos, hεle, hn1, hZ, hY, hY2⟩

private lemma rpow_ih_ge {n m t t' : ℕ} (hn1 : (1 : ℝ) ≤ (n : ℝ)) (ht' : t' < t)
    (hm : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (m : ℝ)) :
    (n : ℝ) ^ ((4 : ℝ) ^ (-(t : ℤ))) ≤ (m : ℝ) ^ ((4 : ℝ) ^ (-(t' : ℤ))) := by
  have hεpos : 0 < (4 : ℝ) ^ (-(t : ℤ)) := zpow_pos (by norm_num) _
  have h4ε : 4 * (4 : ℝ) ^ (-(t : ℤ)) ≤ (4 : ℝ) ^ (-(t' : ℤ)) := by
    have heq : 4 * (4 : ℝ) ^ (-(t : ℤ)) = (4 : ℝ) ^ ((1 : ℤ) + -(t : ℤ)) := by
      rw [zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0), zpow_one]
    rw [heq]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hZ1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hn1 (by norm_num)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := hZ1.trans hm
  calc (n : ℝ) ^ ((4 : ℝ) ^ (-(t : ℤ)))
      = ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 * (4 : ℝ) ^ (-(t : ℤ))) := by
          rw [← Real.rpow_mul (by linarith)]; congr 1; ring
    _ ≤ (m : ℝ) ^ (4 * (4 : ℝ) ^ (-(t : ℤ))) :=
          Real.rpow_le_rpow (by linarith) hm (by positivity)
    _ ≤ (m : ℝ) ^ ((4 : ℝ) ^ (-(t' : ℤ))) :=
          Real.rpow_le_rpow_of_exponent_le hm1 h4ε


private lemma card_filter_Ico {n l r : ℕ} (hrn : r ≤ n) :
    (Finset.univ.filter fun x : Fin n => l ≤ x.val ∧ x.val < r).card = r - l := by
  have hbij : (Finset.univ.filter fun x : Fin n => l ≤ x.val ∧ x.val < r).card =
      (Finset.Ico l r).card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h; exact Fin.ext h
    · intro y hy
      have h := Finset.mem_Ico.mp hy
      exact ⟨⟨y, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

private lemma card_ge_Z_of_pigeonhole {X Y Z : ℝ} (hX : 2 < X) (hZ : 16 < Z)
    (hY : 16 * X ^ 2 * Z < Y) {p w q : ℕ}
    (hp : Y / 4 ≤ (p : ℝ)) (hw : (w : ℝ) < X) (hbound : p - w ≤ q * (w + 1)) :
    Z ≤ (q : ℝ) := by
  have h1r : (p : ℝ) - (w : ℝ) ≤ (q : ℝ) * ((w : ℝ) + 1) := by
    by_cases hle : w ≤ p
    · exact_mod_cast hbound
    · have : (p : ℝ) < (w : ℝ) := by exact_mod_cast (not_le.mp hle)
      have : (0 : ℝ) ≤ (q : ℝ) * ((w : ℝ) + 1) := by positivity
      linarith
  have hX1 : X + 1 ≤ 2 * X := by linarith
  have hX2 : 2 * X ≤ X ^ 2 := by nlinarith
  have hXZ : (X + 1) * Z ≤ X ^ 2 * Z := by nlinarith
  have hXle : X ≤ X ^ 2 * Z := by nlinarith
  have hlow : (X + 1) * Z ≤ (p : ℝ) - (w : ℝ) := by linarith
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
  have hmul : (X + 1) * Z ≤ (q : ℝ) * (X + 1) := by nlinarith
  nlinarith

/-- Main left-heavy inductive step of `maxInduced_dichotomy`. -/
private lemma dichotomy_step_left {a b n : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (L : Equiv.Perm (Fin a)) (R : Equiv.Perm (Fin b))
    (hL : HasLeftProperty L) (hR : HasRightProperty R)
    (s : Fin n → ℕ)
    (hn : 2 < (n : ℝ) ^ ((4 : ℝ) ^ (-((a + b : ℕ) : ℤ))))
    (ih : ∀ {a' b' : ℕ}, a' + b' < a + b →
      ∀ (L' : Equiv.Perm (Fin a')) (R' : Equiv.Perm (Fin b')),
        HasLeftProperty L' → HasRightProperty R' →
        ∀ (n' : ℕ) (s' : Fin n' → ℕ),
          ContainsMaxInducedPattern s' L' ∨ ContainsMaxInducedPattern s' R' ∨
          ∃ (m : ℕ) (idx : Fin m ↪o Fin n'),
            IsMaxInduced s' idx ∧ IsHomogeneous (s' ∘ idx) ∧
            (n' : ℝ) ^ ((4 : ℝ) ^ (-((a' + b' : ℕ) : ℤ))) ≤ (m : ℝ))
    (l r : ℕ) (hrn : r ≤ n) (j : Fin n)
    (hjl : l ≤ j.val) (hjr : j.val < r)
    (hjmax : ∀ i : Fin n, l ≤ i.val → i.val < r → s i ≤ s j)
    (hright_gap : Nat.floor ((n : ℝ) ^ (1 - (4 : ℝ) ^ (-((a + b : ℕ) : ℤ))) / 2) ≤ r - 1 - j.val)
    (M : Finset (Fin n))
    (hMsub : ∀ u ∈ M, l ≤ u.val ∧ u.val < r)
    (hMcard : M.card = Nat.floor ((n : ℝ) ^ ((1 - (4 : ℝ) ^ (-((a + b : ℕ) : ℤ))) / 2)))
    (hMtop : ∀ u ∈ M, ∀ v : Fin n, l ≤ v.val → v.val < r → v ∉ M → s v ≤ s u)
    (hMl_big : M.card - 1 ≤ 2 * (M.filter fun u => u.val < j.val).card)
    (hFm_small : ((Finset.univ.filter fun i : Fin n =>
      l ≤ i.val ∧ i.val < r ∧ s i = s j).card : ℝ) <
      (n : ℝ) ^ ((4 : ℝ) ^ (-((a + b : ℕ) : ℤ)))) :
    ContainsMaxInducedPattern s L ∨ ContainsMaxInducedPattern s R ∨
    ∃ (m : ℕ) (idx : Fin m ↪o Fin n),
      IsMaxInduced s idx ∧ IsHomogeneous (s ∘ idx) ∧
      (n : ℝ) ^ ((4 : ℝ) ^ (-((a + b : ℕ) : ℤ))) ≤ (m : ℝ) := by
  set t := a + b
  set ε : ℝ := (4 : ℝ) ^ (-(t : ℤ))
  set X : ℝ := (n : ℝ) ^ ε
  set Y : ℝ := (n : ℝ) ^ ((1 - ε) / 2)
  set Z : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
  obtain ⟨hεpos, hεle, hn1, hZ, hY, hY2⟩ := dichotomy_master_ineqs (by omega : 6 ≤ t) hn
  have hYbig : 1024 < Y := by nlinarith
  set T : ℕ := Nat.floor ((n : ℝ) ^ (1 - ε) / 2)
  set K : ℕ := Nat.floor Y
  have hK_le : (K : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hK_gt : Y - 1 < (K : ℝ) := Nat.sub_one_lt_floor Y
  have hT_gt : Y ^ 2 / 2 - 1 < (T : ℝ) := by rw [hY2]; exact Nat.sub_one_lt_floor _
  -- Step 1: Subinterval `I = [uI, vI) ⊆ [j + 1, r)` disjoint from `M`
  let Sr : Finset (Fin n) := Finset.univ.filter fun i : Fin n => j.val + 1 ≤ i.val ∧ i.val < r
  let Mr : Finset (Fin n) := M.filter fun u => j.val + 1 ≤ u.val ∧ u.val < r
  have hMr_le : Mr.card ≤ K := by
    rw [← hMcard]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have hSr_card : Sr.card = r - 1 - j.val := by rw [card_filter_Ico hrn]; omega
  obtain ⟨uI, vI, huI, huvI, hvI, hIdisj, hIbound⟩ :=
    interval_pigeonhole (j.val + 1) r (by omega) Sr Mr
      (fun x hx => (Finset.mem_filter.mp hx).2) (fun x hx => (Finset.mem_filter.mp hx).2)
  let I : Finset (Fin n) := Finset.univ.filter fun x : Fin n => uI ≤ x.val ∧ x.val < vI
  have hI_eq : Sr.filter (fun x => uI ≤ x.val ∧ x.val < vI) = I := by
    ext x; simp only [Sr, I, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨by omega, by omega⟩, h⟩⟩
  rw [hI_eq] at hIbound
  have hI_card_real : Y / 4 ≤ (I.card : ℝ) := by
    have h1 : T - K ≤ I.card * (K + 1) := by
      have hdiff := Finset.le_card_sdiff Mr Sr
      calc T - K ≤ r - 1 - j.val - Mr.card := by omega
        _ ≤ (Sr \ Mr).card := by rw [← hSr_card]; exact hdiff
        _ ≤ I.card * (Mr.card + 1) := hIbound
        _ ≤ I.card * (K + 1) := Nat.mul_le_mul_left _ (by omega)
    have h1r : (T : ℝ) - (K : ℝ) ≤ (I.card : ℝ) * ((K : ℝ) + 1) := by
      by_cases hTK : K ≤ T
      · exact_mod_cast h1
      · have : (T : ℝ) < (K : ℝ) := by exact_mod_cast (not_le.mp hTK)
        have : (0 : ℝ) ≤ (I.card : ℝ) * ((K : ℝ) + 1) := by positivity
        linarith
    nlinarith
  have hIne : I.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (I.card : ℝ) := by linarith
    exact_mod_cast this)
  -- Step 2: Maximum level set `Im` of `I`
  obtain ⟨xMax, hxMaxI, hxMax⟩ := I.exists_max_image s hIne
  let Im : Finset (Fin n) := I.filter fun x => s x = s xMax
  by_cases hIm_big : X ≤ (Im.card : ℝ)
  · right; right
    refine ⟨Im.card, Im.orderEmbOfFin rfl, ?_, ?_, hIm_big⟩
    · rw [isMaxInduced_iff]
      intro i hi x hx1 hx2
      have h1 := Finset.orderEmbOfFin_mem Im rfl i
      have h2 := Finset.orderEmbOfFin_mem Im rfl ⟨i.val + 1, hi⟩
      have h1I := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have h2I := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      have hxI : x ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        le_trans h1I.1 hx1, lt_of_le_of_lt hx2 h2I.2⟩
      have hval : s (Im.orderEmbOfFin rfl i) = s xMax := (Finset.mem_filter.mp h1).2
      exact (hxMax x hxI).trans (by rw [← hval]; exact le_max_left _ _)
    · rw [isHomogeneous_iff]; left
      intro i₁ i₂ _
      have h1 : s (Im.orderEmbOfFin rfl i₁) = s xMax :=
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Im rfl i₁)).2
      have h2 : s (Im.orderEmbOfFin rfl i₂) = s xMax :=
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Im rfl i₂)).2
      simp only [Function.comp_apply, h1, h2, le_refl]
  · push Not at hIm_big
    -- Step 3: Subinterval `B = [uB, vB) ⊆ I \ Im`
    obtain ⟨uB, vB, huB, huvB, hvB, hBdisj, hBbound⟩ :=
      interval_pigeonhole uI vI huvI I Im
        (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2)
    let B : Finset (Fin n) := Finset.univ.filter fun x : Fin n => uB ≤ x.val ∧ x.val < vB
    have hB_eq : I.filter (fun x => uB ≤ x.val ∧ x.val < vB) = B := by
      ext x; simp only [I, B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨by omega, by omega⟩, h⟩⟩
    rw [hB_eq] at hBbound
    have hB_card_real : Z ≤ (B.card : ℝ) :=
      card_ge_Z_of_pigeonhole hn hZ hY hI_card_real hIm_big
        ((Finset.le_card_sdiff Im I).trans hBbound)
    -- Step 4: Subinterval `J = [uJ, vJ) ⊆ [l, j) \ Fm` and `A = Ml ∩ J`
    let Ml : Finset (Fin n) := M.filter fun u => u.val < j.val
    let Fm : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
      l ≤ i.val ∧ i.val < r ∧ s i = s j
    let Fml : Finset (Fin n) := Fm.filter fun i => i.val < j.val
    obtain ⟨uJ, vJ, huJ, huvJ, hvJ, hJdisj, hJbound⟩ :=
      interval_pigeonhole l j.val hjl Ml Fml
        (fun x hx => ⟨(hMsub x (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩)
        (fun x hx => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1,
          (Finset.mem_filter.mp hx).2⟩)
    let A : Finset (Fin n) := Ml.filter fun x => uJ ≤ x.val ∧ x.val < vJ
    have hMl_real : Y / 4 ≤ (Ml.card : ℝ) := by
      have hK1 : 1 ≤ M.card := by
        rw [hMcard]; exact Nat.le_floor (by norm_num; linarith)
      have h1 : (M.card : ℝ) - 1 ≤ 2 * (Ml.card : ℝ) := by
        have hcast : ((M.card - 1 : ℕ) : ℝ) ≤ ((2 * Ml.card : ℕ) : ℝ) := by
          exact_mod_cast hMl_big
        rw [Nat.cast_sub hK1, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcast
        exact hcast
      rw [hMcard] at h1
      change (K : ℝ) - 1 ≤ 2 * (Ml.card : ℝ) at h1
      nlinarith
    have hFml_lt : (Fml.card : ℝ) < X :=
      lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hFm_small
    have hA_card_real : Z ≤ (A.card : ℝ) :=
      card_ge_Z_of_pigeonhole hn hZ hY hMl_real hFml_lt
        ((Finset.le_card_sdiff Fml Ml).trans hJbound)
    -- Step 5: Value separation and max-inducedness transfer for `A` and `B`
    let embA : Fin A.card ↪o Fin n := A.orderEmbOfFin rfl
    let embB : Fin B.card ↪o Fin n := B.orderEmbOfFin rfl
    have hembA_mem : ∀ y, embA y ∈ A := Finset.orderEmbOfFin_mem A rfl
    have hembB_mem : ∀ y, embB y ∈ B := Finset.orderEmbOfFin_mem B rfl
    have hA_max_lift : ∀ {m : ℕ} (idx : Fin m ↪o Fin A.card),
        IsMaxInduced (s ∘ embA) idx → IsMaxInduced s (idx.trans embA) := by
      intro m idx hidx
      rw [isMaxInduced_iff] at hidx ⊢
      intro i hi x hx1 hx2
      have h1A := hembA_mem (idx i)
      have h2A := hembA_mem (idx ⟨i.val + 1, hi⟩)
      have h1M : embA (idx i) ∈ M := (Finset.mem_filter.mp (Finset.mem_filter.mp h1A).1).1
      have h1J := (Finset.mem_filter.mp h1A).2
      have h2J := (Finset.mem_filter.mp h2A).2
      have hxJ : uJ ≤ x.val ∧ x.val < vJ := ⟨le_trans h1J.1 hx1, lt_of_le_of_lt hx2 h2J.2⟩
      by_cases hxM : x ∈ M
      · have hxA : x ∈ A := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hxM, by omega⟩, hxJ⟩
        have hmem : x ∈ Set.range embA := by
          rw [Finset.range_orderEmbOfFin]; exact hxA
        obtain ⟨y, rfl⟩ := hmem
        exact hidx i hi y (embA.le_iff_le.mp hx1) (embA.le_iff_le.mp hx2)
      · exact (hMtop (embA (idx i)) h1M x (by omega) (by omega) hxM).trans (le_max_left _ _)
    have hB_max_lift : ∀ {m : ℕ} (idx : Fin m ↪o Fin B.card),
        IsMaxInduced (s ∘ embB) idx → IsMaxInduced s (idx.trans embB) := by
      intro m idx hidx
      rw [isMaxInduced_iff] at hidx ⊢
      intro i hi x hx1 hx2
      have h1B := (Finset.mem_filter.mp (hembB_mem (idx i))).2
      have h2B := (Finset.mem_filter.mp (hembB_mem (idx ⟨i.val + 1, hi⟩))).2
      have hxB : x ∈ B := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_trans h1B.1 hx1, lt_of_le_of_lt hx2 h2B.2⟩
      have hmem : x ∈ Set.range embB := by
        rw [Finset.range_orderEmbOfFin]; exact hxB
      obtain ⟨y, rfl⟩ := hmem
      exact hidx i hi y (embB.le_iff_le.mp hx1) (embB.le_iff_le.mp hx2)
    have hxMax_notM : xMax ∉ M := by
      intro hxM
      have hxI := (Finset.mem_filter.mp hxMaxI).2
      exact hIdisj xMax (Finset.mem_filter.mpr ⟨hxM, by omega, by omega⟩) hxI
    have hval_Aj : ∀ y : Fin A.card, s (embA y) < s j := by
      intro y
      have hyA := hembA_mem y
      have hyM := (Finset.mem_filter.mp (Finset.mem_filter.mp hyA).1).1
      have hyJ := (Finset.mem_filter.mp hyA).2
      have hle : s (embA y) ≤ s j := hjmax _ (hMsub _ hyM).1 (hMsub _ hyM).2
      have hne : s (embA y) ≠ s j := by
        intro heq
        have hyFml : embA y ∈ Fml := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hMsub _ hyM).1, (hMsub _ hyM).2, heq⟩,
            by omega⟩
        exact hJdisj (embA y) hyFml hyJ
      exact lt_of_le_of_ne hle hne
    have hval_BxMax : ∀ y : Fin B.card, s (embB y) < s xMax := by
      intro y
      have hyB := (Finset.mem_filter.mp (hembB_mem y)).2
      have hyI : embB y ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
      have hle : s (embB y) ≤ s xMax := hxMax _ hyI
      have hne : s (embB y) ≠ s xMax := by
        intro heq
        exact hBdisj (embB y) (Finset.mem_filter.mpr ⟨hyI, heq⟩) hyB
      exact lt_of_le_of_ne hle hne
    have hval_Bj : ∀ y : Fin B.card, s (embB y) < s j := fun y =>
      lt_of_lt_of_le (hval_BxMax y)
        (hjmax xMax (by have := (Finset.mem_filter.mp hxMaxI).2; omega)
          (by have := (Finset.mem_filter.mp hxMaxI).2; omega))
    have hval_BA : ∀ yA : Fin A.card, ∀ yB : Fin B.card, s (embB yB) < s (embA yA) := by
      intro yA yB
      have hyM : embA yA ∈ M :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (hembA_mem yA)).1).1
      have hxMax_le : s xMax ≤ s (embA yA) :=
        hMtop _ hyM xMax (by have := (Finset.mem_filter.mp hxMaxI).2; omega)
          (by have := (Finset.mem_filter.mp hxMaxI).2; omega) hxMax_notM
      exact lt_of_lt_of_le (hval_BxMax yB) hxMax_le
    -- Step 6: Apply IH to `(splitLeftL, R)` on `A` and `(splitLeftR, R)` on `B`
    have ha0 : 0 < a := by omega
    let kmax := L.symm ⟨a - 1, by omega⟩
    have ha₁_lt : kmax.val + b < a + b := by have := kmax.isLt; omega
    have ha₂_lt : a - 1 - kmax.val + b < a + b := by omega
    rcases ih ha₁_lt (splitLeftL ha0 L hL) R (splitLeftL_hasLeftProperty ha0 L hL) hR
        A.card (s ∘ embA) with hAL | hAR | ⟨m, idx, hm, hh, hlen⟩
    · rcases ih ha₂_lt (splitLeftR ha0 L hL) R (splitLeftR_hasLeftProperty ha0 L hL) hR
          B.card (s ∘ embB) with hBL | hBR | ⟨m, idx, hm, hh, hlen⟩
      · left
        obtain ⟨idxA, hidxA_max, hidxA_iso⟩ := containsMaxInducedPattern_iff.mp hAL
        obtain ⟨idxB, hidxB_max, hidxB_iso⟩ := containsMaxInducedPattern_iff.mp hBL
        exact splice_leftPerm ha0 L hL s l r j hjl hjr hjmax
          (idxA.trans embA) (idxB.trans embB)
          (hA_max_lift idxA hidxA_max) (hB_max_lift idxB hidxB_max)
          hidxA_iso hidxB_iso
          (fun i => by
            simp only [RelEmbedding.trans_apply]
            have h1 := (Finset.mem_filter.mp (hembA_mem (idxA i))).2
            exact ⟨by omega, by omega⟩)
          (fun i => by
            simp only [RelEmbedding.trans_apply]
            have h := (Finset.mem_filter.mp (hembB_mem (idxB i))).2
            exact ⟨by omega, by omega⟩)
          (fun i => hval_Aj (idxA i))
          (fun i => hval_Bj (idxB i))
          (fun i₁ i₂ => hval_BA (idxA i₁) (idxB i₂))
      · right; left
        obtain ⟨idx, hm, hi⟩ := containsMaxInducedPattern_iff.mp hBR
        exact containsMaxInducedPattern_iff.mpr ⟨idx.trans embB, hB_max_lift idx hm, hi⟩
      · right; right
        exact ⟨m, idx.trans embB, hB_max_lift idx hm, hh,
          (rpow_ih_ge hn1 ha₂_lt hB_card_real).trans hlen⟩
    · right; left
      obtain ⟨idx, hm, hi⟩ := containsMaxInducedPattern_iff.mp hAR
      exact containsMaxInducedPattern_iff.mpr ⟨idx.trans embA, hA_max_lift idx hm, hi⟩
    · right; right
      exact ⟨m, idx.trans embA, hA_max_lift idx hm, hh,
        (rpow_ih_ge hn1 ha₁_lt hA_card_real).trans hlen⟩

/-- Quantitative max-induced Erdős–Hajnal dichotomy (core of Theorem `thm:indEHfam`):
every sequence `s : Fin n → ℕ` contains a max-induced copy of `L` (left property), a max-induced
copy of `R` (right property), or a max-induced homogeneous subsequence of length at least
`n ^ (4 ^ (-(|L| + |R|)))`. -/
theorem maxInduced_dichotomy {a b : ℕ} (L : Equiv.Perm (Fin a)) (R : Equiv.Perm (Fin b))
    (hL : HasLeftProperty L) (hR : HasRightProperty R) (n : ℕ) (s : Fin n → ℕ) :
    ContainsMaxInducedPattern s L ∨
    ContainsMaxInducedPattern s R ∨
    ∃ (m : ℕ) (idx : Fin m ↪o Fin n),
      IsMaxInduced s idx ∧ IsHomogeneous (s ∘ idx) ∧
      (n : ℝ) ^ ((4 : ℝ) ^ (-((a + b : ℕ) : ℤ))) ≤ (m : ℝ) := by
  suffices hmain : ∀ t : ℕ, ∀ {a b : ℕ}, a + b = t →
      ∀ (L : Equiv.Perm (Fin a)) (R : Equiv.Perm (Fin b)),
        HasLeftProperty L → HasRightProperty R →
        ∀ (n : ℕ) (s : Fin n → ℕ),
          ContainsMaxInducedPattern s L ∨ ContainsMaxInducedPattern s R ∨
          ∃ (m : ℕ) (idx : Fin m ↪o Fin n),
            IsMaxInduced s idx ∧ IsHomogeneous (s ∘ idx) ∧
            (n : ℝ) ^ ((4 : ℝ) ^ (-((a + b : ℕ) : ℤ))) ≤ (m : ℝ) from
    hmain (a + b) rfl L R hL hR n s
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih_t =>
    intro a b hab L R hL hR n s
    set ε : ℝ := (4 : ℝ) ^ (-((a + b : ℕ) : ℤ))
    have hε0 : 0 < ε := zpow_pos (by norm_num) _
    have hε1 : ε ≤ 1 := by
      calc (4 : ℝ) ^ (-((a + b : ℕ) : ℤ)) ≤ (4 : ℝ) ^ (0 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 := by norm_num
    by_cases ha2 : a ≤ 2
    · rcases maxInduced_of_le_two ha2 L s ε hε0 hε1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · by_cases hb2 : b ≤ 2
      · rcases maxInduced_of_le_two hb2 R s ε hε0 hε1 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · have ha3 : 3 ≤ a := by omega
        have hb3 : 3 ≤ b := by omega
        by_cases hn_small : (n : ℝ) ^ ε ≤ 2
        · rcases n with _ | _ | n
          · right; right
            refine ⟨0, OrderEmbedding.ofStrictMono Fin.elim0 (fun i => i.elim0),
              isMaxInduced_iff.mpr (fun j => j.elim0),
              isHomogeneous_iff.mpr (Or.inl fun i => i.elim0), ?_⟩
            simp [Real.zero_rpow (ne_of_gt hε0)]
          · right; right
            refine ⟨1, RelEmbedding.refl (· ≤ ·),
              isMaxInduced_iff.mpr (fun j hj => by omega),
              isHomogeneous_iff.mpr (Or.inl fun i j _ => by
                have : i = j := Subsingleton.elim i j; subst this; exact le_rfl), ?_⟩
            simp
          · right; right
            let emb2 : Fin 2 ↪o Fin (n + 2) :=
              OrderEmbedding.ofStrictMono (fun i => ⟨i.val, by omega⟩) (fun _ _ h => h)
            have hemb2 : ∀ i, (emb2 i).val = i.val := fun _ => rfl
            refine ⟨2, emb2, ?_, ?_, by exact_mod_cast hn_small⟩
            · rw [isMaxInduced_iff]
              intro j hj r hr1 hr2
              have hj0 : j.val = 0 := by omega
              have h2 : r.val ≤ 1 := by
                have h := Fin.le_def.mp hr2
                rw [hemb2] at h; dsimp at h; omega
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with hr0 | hr1'
              · rw [show r = emb2 j from Fin.ext (by rw [hemb2]; omega)]
                exact le_max_left _ _
              · rw [show r = emb2 ⟨j.val + 1, hj⟩ from Fin.ext (by rw [hemb2]; dsimp; omega)]
                exact le_max_right _ _
            · rw [isHomogeneous_iff]
              by_cases hle : s (emb2 0) ≤ s (emb2 1)
              · left; intro i₁ i₂ h12
                fin_cases i₁ <;> fin_cases i₂
                · exact le_rfl
                · exact hle
                · exact absurd h12 (by decide)
                · exact le_rfl
              · push Not at hle
                right; intro i₁ i₂ h12
                fin_cases i₁ <;> fin_cases i₂
                · exact le_rfl
                · exact le_of_lt hle
                · exact absurd h12 (by decide)
                · exact le_rfl
        · push Not at hn_small
          have hih : ∀ {a' b' : ℕ}, a' + b' < a + b →
              ∀ (L' : Equiv.Perm (Fin a')) (R' : Equiv.Perm (Fin b')),
                HasLeftProperty L' → HasRightProperty R' →
                ∀ (n' : ℕ) (s' : Fin n' → ℕ),
                  ContainsMaxInducedPattern s' L' ∨ ContainsMaxInducedPattern s' R' ∨
                  ∃ (m : ℕ) (idx : Fin m ↪o Fin n'),
                    IsMaxInduced s' idx ∧ IsHomogeneous (s' ∘ idx) ∧
                    (n' : ℝ) ^ ((4 : ℝ) ^ (-((a' + b' : ℕ) : ℤ))) ≤ (m : ℝ) :=
            fun hlt L' R' hL' hR' n' s' => ih_t _ (hab ▸ hlt) rfl L' R' hL' hR' n' s'
          obtain ⟨_, hεle, hn1, hZ, hY, hY2⟩ :=
            dichotomy_master_ineqs (by omega : 6 ≤ a + b) hn_small
          set X : ℝ := (n : ℝ) ^ ε
          set Y : ℝ := (n : ℝ) ^ ((1 - ε) / 2)
          set T : ℕ := Nat.floor ((n : ℝ) ^ (1 - ε) / 2)
          set K : ℕ := Nat.floor Y
          have hYbig : 1024 < Y := by nlinarith
          have hTpos : 1 ≤ T := Nat.le_floor (by rw [← hY2]; nlinarith)
          have hTX : 2 * X * (T : ℝ) ≤ (n : ℝ) := by
            have hTle : (T : ℝ) ≤ (n : ℝ) ^ (1 - ε) / 2 := Nat.floor_le (by positivity)
            have hprod : X * (n : ℝ) ^ (1 - ε) = (n : ℝ) := by
              rw [← Real.rpow_add (by linarith)]
              simp
            nlinarith
          rcases trim_interval_or_homogeneous s T hTpos X hTX with hhom |
              ⟨l, r, j, hjl, hjr, hrn, hjmax, hgapL, hgapR⟩
          · exact Or.inr (Or.inr hhom)
          · let Fm : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
              l ≤ i.val ∧ i.val < r ∧ s i = s j
            by_cases hFm_big : X ≤ (Fm.card : ℝ)
            · right; right
              refine ⟨Fm.card, Fm.orderEmbOfFin rfl, ?_, ?_, hFm_big⟩
              · rw [isMaxInduced_iff]
                intro i hi x hx1 hx2
                have h1 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Fm rfl i)).2
                have h2 :=
                  (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Fm rfl ⟨i.val + 1, hi⟩)).2
                have hxl : l ≤ x.val := le_trans h1.1 hx1
                have hxr : x.val < r := lt_of_le_of_lt hx2 h2.2.1
                exact (hjmax x hxl hxr).trans (by rw [← h1.2.2]; exact le_max_left _ _)
              · rw [isHomogeneous_iff]; left
                intro i₁ i₂ _
                have h1 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Fm rfl i₁)).2.2.2
                have h2 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Fm rfl i₂)).2.2.2
                simp only [Function.comp_apply, h1, h2, le_refl]
            · push Not at hFm_big
              let S' : Finset (Fin n) :=
                Finset.univ.filter fun i : Fin n => l ≤ i.val ∧ i.val < r
              have hS'card : S'.card = r - l := card_filter_Ico hrn
              have hK_le_S' : K ≤ S'.card := by
                have hT_gt : Y ^ 2 / 2 - 1 < (T : ℝ) := by rw [hY2]; exact Nat.sub_one_lt_floor _
                have hK_le : (K : ℝ) ≤ Y := Nat.floor_le (by linarith)
                have hK_lt_2T : K ≤ 2 * T := by
                  have : (K : ℝ) ≤ (2 * T : ℝ) := by nlinarith
                  exact_mod_cast this
                rw [hS'card]; omega
              obtain ⟨M, hMsubS, hMcard, hMtopS⟩ := exists_top_subset S' s K hK_le_S'
              have hMsub : ∀ u ∈ M, l ≤ u.val ∧ u.val < r :=
                fun u hu => (Finset.mem_filter.mp (hMsubS hu)).2
              have hMtop : ∀ u ∈ M, ∀ v : Fin n, l ≤ v.val → v.val < r → v ∉ M → s v ≤ s u :=
                fun u hu v h1 h2 hvM =>
                  hMtopS u hu v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩) hvM
              have hjM : j ∈ M := by
                by_contra hjnot
                have hM_sub_Fm : M ⊆ Fm := by
                  intro u hu
                  have huS := hMsub u hu
                  have hge : s j ≤ s u := hMtop u hu j hjl hjr hjnot
                  have hle : s u ≤ s j := hjmax u huS.1 huS.2
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huS.1, huS.2, le_antisymm hle hge⟩
                have hle_card : (M.card : ℝ) ≤ (Fm.card : ℝ) := by
                  exact_mod_cast Finset.card_le_card hM_sub_Fm
                have hK_gt : Y - 1 < (K : ℝ) := Nat.sub_one_lt_floor Y
                rw [hMcard] at hle_card
                nlinarith
              by_cases hMl_big : M.card - 1 ≤ 2 * (M.filter fun u => u.val < j.val).card
              · exact dichotomy_step_left ha3 hb3 L R hL hR s hn_small hih l r hrn j hjl hjr
                  hjmax hgapR M hMsub hMcard hMtop hMl_big hFm_big
              · -- Symmetric right-heavy case: reverse `s` and swap `(L, R)`
                have hMr_big : M.card - 1 ≤ 2 * (M.filter fun u => j.val < u.val).card := by
                  have hdisj : Disjoint (M.filter fun u => u.val < j.val)
                      (M.filter fun u => j.val < u.val) := by
                    rw [Finset.disjoint_left]
                    intro u h1 h2
                    have := (Finset.mem_filter.mp h1).2
                    have := (Finset.mem_filter.mp h2).2
                    omega
                  have hunion : (M.filter fun u => u.val < j.val) ∪
                      (M.filter fun u => j.val < u.val) = M.erase j := by
                    ext u
                    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
                    constructor
                    · rintro (⟨huM, hlt⟩ | ⟨huM, hgt⟩)
                      · exact ⟨fun h => by subst h; omega, huM⟩
                      · exact ⟨fun h => by subst h; omega, huM⟩
                    · rintro ⟨hne, huM⟩
                      have hne' : u.val ≠ j.val := fun h => hne (Fin.ext h)
                      rcases lt_or_gt_of_ne hne' with h | h
                      · exact Or.inl ⟨huM, h⟩
                      · exact Or.inr ⟨huM, h⟩
                  have hsum := Finset.card_union_of_disjoint hdisj
                  rw [hunion, Finset.card_erase_of_mem hjM] at hsum
                  omega
                have hcomm : b + a = a + b := Nat.add_comm b a
                let M' : Finset (Fin n) := M.image Fin.rev
                have hM'card : M'.card =
                    Nat.floor ((n : ℝ) ^ ((1 - (4 : ℝ) ^ (-((b + a : ℕ) : ℤ))) / 2)) := by
                  rw [Finset.card_image_of_injective _ Fin.rev_injective, hMcard, hcomm]
                have hM'sub : ∀ u ∈ M', n - r ≤ u.val ∧ u.val < n - l := by
                  intro u hu
                  obtain ⟨v, hvM, rfl⟩ := Finset.mem_image.mp hu
                  have hv := hMsub v hvM
                  simp only [Fin.val_rev]; omega
                have hM'top : ∀ u ∈ M', ∀ v : Fin n, n - r ≤ v.val → v.val < n - l →
                    v ∉ M' → (s ∘ Fin.rev) v ≤ (s ∘ Fin.rev) u := by
                  intro u hu v h1 h2 hvM'
                  obtain ⟨u₀, hu₀M, rfl⟩ := Finset.mem_image.mp hu
                  simp only [Function.comp_apply, Fin.rev_rev]
                  have hv_notM : Fin.rev v ∉ M := fun h =>
                    hvM' (Finset.mem_image.mpr ⟨Fin.rev v, h, Fin.rev_rev v⟩)
                  exact hMtop u₀ hu₀M (Fin.rev v) (by simp [Fin.val_rev]; omega)
                    (by simp [Fin.val_rev]; omega) hv_notM
                have hM'l_big : M'.card - 1 ≤
                    2 * (M'.filter fun u => u.val < (Fin.rev j).val).card := by
                  have hcard_eq : (M'.filter fun u => u.val < (Fin.rev j).val).card =
                      (M.filter fun u => j.val < u.val).card := by
                    refine Finset.card_bij (fun u _ => Fin.rev u) ?_ ?_ ?_
                    · intro u hu
                      obtain ⟨huM', hlt⟩ := Finset.mem_filter.mp hu
                      obtain ⟨v, hvM, rfl⟩ := Finset.mem_image.mp huM'
                      rw [Fin.rev_rev]
                      refine Finset.mem_filter.mpr ⟨hvM, ?_⟩
                      simp only [Fin.val_rev] at hlt; omega
                    · intro u₁ _ u₂ _ h; exact Fin.rev_injective h
                    · intro v hv
                      obtain ⟨hvM, hgt⟩ := Finset.mem_filter.mp hv
                      refine ⟨Fin.rev v, Finset.mem_filter.mpr
                        ⟨Finset.mem_image.mpr ⟨v, hvM, rfl⟩, ?_⟩, Fin.rev_rev v⟩
                      simp only [Fin.val_rev]; omega
                  rw [hcard_eq, Finset.card_image_of_injective _ Fin.rev_injective]
                  exact hMr_big
                have hFm'_small : ((Finset.univ.filter fun i : Fin n =>
                    n - r ≤ i.val ∧ i.val < n - l ∧
                      (s ∘ Fin.rev) i = (s ∘ Fin.rev) (Fin.rev j)).card : ℝ) <
                    (n : ℝ) ^ ((4 : ℝ) ^ (-((b + a : ℕ) : ℤ))) := by
                  have hcard_eq : (Finset.univ.filter fun i : Fin n =>
                      n - r ≤ i.val ∧ i.val < n - l ∧
                        (s ∘ Fin.rev) i = (s ∘ Fin.rev) (Fin.rev j)).card = Fm.card := by
                    refine Finset.card_bij (fun i _ => Fin.rev i) ?_ ?_ ?_
                    · intro i hi
                      have h := (Finset.mem_filter.mp hi).2
                      simp only [Function.comp_apply, Fin.rev_rev] at h
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        by simp [Fin.val_rev]; omega, by simp [Fin.val_rev]; omega, h.2.2⟩
                    · intro i₁ _ i₂ _ h; exact Fin.rev_injective h
                    · intro v hv
                      have h := (Finset.mem_filter.mp hv).2
                      refine ⟨Fin.rev v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        by simp [Fin.val_rev]; omega, by simp [Fin.val_rev]; omega,
                        by simpa [Function.comp_apply, Fin.rev_rev] using h.2.2⟩, Fin.rev_rev v⟩
                  rw [hcard_eq, hcomm]; exact hFm_big
                have hgapR' : Nat.floor
                    ((n : ℝ) ^ (1 - (4 : ℝ) ^ (-((b + a : ℕ) : ℤ))) / 2) ≤
                    n - l - 1 - (Fin.rev j).val := by
                  have hT_eq : Nat.floor
                      ((n : ℝ) ^ (1 - (4 : ℝ) ^ (-((b + a : ℕ) : ℤ))) / 2) = T := by
                    rw [hcomm]
                  rw [hT_eq, Fin.val_rev]; omega
                have hstep := dichotomy_step_left hb3 ha3 (reversePerm R) (reversePerm L)
                  ((hasLeftProperty_reversePerm_iff R).mpr hR)
                  ((hasRightProperty_reversePerm_iff L).mpr hL)
                  (s ∘ Fin.rev) (by rw [hcomm]; exact hn_small)
                  (fun hlt => hih (by omega))
                  (n - r) (n - l) (by omega) (Fin.rev j)
                  (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega)
                  (fun i h1 h2 => by
                    simpa [Function.comp_apply, Fin.rev_rev] using hjmax (Fin.rev i)
                      (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega))
                  hgapR'
                  M' hM'sub hM'card hM'top hM'l_big hFm'_small
                rcases hstep with hRrev | hLrev | ⟨m, idx, hm, hh, hlen⟩
                · right; left
                  have hrevR : (reversePerm R : Fin b → Fin b) = (R : Fin b → Fin b) ∘ Fin.rev :=
                    funext (reversePerm_apply R)
                  rw [hrevR] at hRrev
                  exact (containsMaxInducedPattern_rev_iff s R).mp hRrev
                · left
                  have hrevL : (reversePerm L : Fin a → Fin a) = (L : Fin a → Fin a) ∘ Fin.rev :=
                    funext (reversePerm_apply L)
                  rw [hrevL] at hLrev
                  exact (containsMaxInducedPattern_rev_iff s L).mp hLrev
                · right; right
                  rw [hcomm] at hlen
                  exact ⟨m, revOrderEmb idx, isMaxInduced_revOrderEmb hm,
                    isHomogeneous_revOrderEmb hh, hlen⟩

/-- Asymptotic growth lemma: for every `c > 0`, `(2 ^ (k + 1) - 1) ^ c > k + 1` for some `k`. -/
lemma exists_avoidingSeq_len_rpow_gt {c : ℝ} (hc : 0 < c) :
    ∃ k : ℕ, (k + 1 : ℝ) < ((2 ^ (k + 1) - 1 : ℕ) : ℝ) ^ c := by
  set r : ℝ := (2 : ℝ) ^ c
  have hr : 1 < r := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by norm_num
      _ < (2 : ℝ) ^ c := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hc
  set δ : ℝ := r - 1
  have hδ : 0 < δ := by linarith
  let m : ℕ := max 2 (Nat.ceil (3 / δ ^ 2) + 1)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_real : 3 / δ ^ 2 < (m : ℝ) := by
    have h1 : (Nat.ceil (3 / δ ^ 2) + 1 : ℕ) ≤ m := le_max_right _ _
    have h2 : 3 / δ ^ 2 ≤ (Nat.ceil (3 / δ ^ 2) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (3 / δ ^ 2) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
    linarith
  have hmδ : 3 < (m : ℝ) * δ ^ 2 := by
    have hpos : 0 < δ ^ 2 := sq_pos_of_pos hδ
    exact (div_lt_iff₀ hpos).mp hm_real
  refine ⟨2 * m, ?_⟩
  have h1 : 1 + (m : ℝ) * δ ≤ r ^ m := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) m
    simpa [δ] using this
  have hpow : ((2 * m : ℕ) + 1 : ℝ) < r ^ (2 * m) := by
    have hsq : (1 + (m : ℝ) * δ) ^ 2 ≤ (r ^ m) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hrm : (r ^ m) ^ 2 = r ^ (2 * m) := by rw [← pow_mul, mul_comm]
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hmul : 3 * (m : ℝ) < (m : ℝ) ^ 2 * δ ^ 2 := by nlinarith
    push_cast
    nlinarith
  have hbase : r ^ (2 * m) ≤ ((2 ^ (2 * m + 1) - 1 : ℕ) : ℝ) ^ c := by
    have hle_nat : 2 ^ (2 * m) ≤ 2 ^ (2 * m + 1) - 1 := by
      have hp : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by ring
      omega
    have hle_real : ((2 ^ (2 * m) : ℕ) : ℝ) ≤ ((2 ^ (2 * m + 1) - 1 : ℕ) : ℝ) := by
      exact_mod_cast hle_nat
    have heq : r ^ (2 * m) = ((2 ^ (2 * m) : ℕ) : ℝ) ^ c := by
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) (2 * m), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ c) (2 * m), ← Real.rpow_mul (by norm_num), mul_comm]
    rw [heq]
    exact Real.rpow_le_rpow (by positivity) hle_real hc.le
  linarith

/-- **Theorem `thm:indEHfam`**: A finite family `F` of patterns has the max-induced Erdős–Hajnal
property iff `F` contains an injective pattern (permutation pattern) with the left property and
an injective pattern with the right property. -/
theorem hasMaxInducedEH_iff_exists_left_right (F : Finset (Σ m : ℕ, Fin m → ℕ)) :
    HasMaxInducedEH F ↔
      (∃ pat ∈ F, Function.Injective pat.2 ∧ HasLeftProperty pat.2) ∧
      (∃ pat ∈ F, Function.Injective pat.2 ∧ HasRightProperty pat.2) := by
  constructor
  · intro hEH
    obtain ⟨c, hEHc⟩ := hasMaxInducedEH_iff.mp hEH
    obtain ⟨hc0, hEH⟩ := hasMaxInducedEHWith_iff.mp hEHc
    constructor
    · -- Must contain an injective pattern with `HasLeftProperty`
      by_contra hno
      push Not at hno
      obtain ⟨k, hk⟩ := exists_avoidingSeq_len_rpow_gt hc0
      let a : Fin (2 ^ (k + 1) - 1) → ℕ := fun i => (reversePerm (avoidingSeq k) i).val
      have havoid : ∀ pat ∈ F, ¬ ContainsMaxInducedPattern a pat.2 := by
        intro pat hpat hcont
        obtain ⟨idx, -, hiso⟩ := containsMaxInducedPattern_iff.mp hcont
        have ha_inj : Function.Injective a :=
          Fin.val_injective.comp (reversePerm (avoidingSeq k)).injective
        have ha_L : HasLeftProperty a :=
          (IsOrderIsomorphic.hasLeftProperty_iff (isOrderIsomorphic_finVal _)).mpr
            ((hasLeftProperty_reversePerm_iff _).mpr (avoidingSeq_hasRightProperty k))
        have hpat_inj : Function.Injective pat.2 :=
          (IsOrderIsomorphic.injective_iff hiso).mp (ha_inj.comp idx.injective)
        have hpat_L : HasLeftProperty pat.2 :=
          (IsOrderIsomorphic.hasLeftProperty_iff hiso).mp (ha_L.comp_strictMono ha_inj idx)
        exact hno pat hpat hpat_inj hpat_L
      obtain ⟨m, idx, hmax, hhom, hlen⟩ := hEH (2 ^ (k + 1) - 1) a havoid
      have ha_eq : a = (fun i => (avoidingSeq k i).val) ∘ Fin.rev := by
        funext i; simp [a, reversePerm_apply]
      rw [ha_eq] at hmax hhom
      have hm_le : m ≤ k + 1 :=
        avoidingSeq_no_long_homogeneous k (revOrderEmb idx)
          (isMaxInduced_revOrderEmb hmax) (isHomogeneous_revOrderEmb hhom)
      have hm_real : (m : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast hm_le
      linarith
    · -- Must contain an injective pattern with `HasRightProperty`
      by_contra hno
      push Not at hno
      obtain ⟨k, hk⟩ := exists_avoidingSeq_len_rpow_gt hc0
      let a : Fin (2 ^ (k + 1) - 1) → ℕ := fun i => (avoidingSeq k i).val
      have havoid : ∀ pat ∈ F, ¬ ContainsMaxInducedPattern a pat.2 := by
        intro pat hpat hcont
        obtain ⟨idx, -, hiso⟩ := containsMaxInducedPattern_iff.mp hcont
        have ha_inj : Function.Injective a :=
          Fin.val_injective.comp (avoidingSeq k).injective
        have ha_R : HasRightProperty a :=
          (IsOrderIsomorphic.hasRightProperty_iff (isOrderIsomorphic_finVal _)).mpr
            (avoidingSeq_hasRightProperty k)
        have hpat_inj : Function.Injective pat.2 :=
          (IsOrderIsomorphic.injective_iff hiso).mp (ha_inj.comp idx.injective)
        have hpat_R : HasRightProperty pat.2 :=
          (IsOrderIsomorphic.hasRightProperty_iff hiso).mp (ha_R.comp_strictMono ha_inj idx)
        exact hno pat hpat hpat_inj hpat_R
      obtain ⟨m, idx, hmax, hhom, hlen⟩ := hEH (2 ^ (k + 1) - 1) a havoid
      have hm_le : m ≤ k + 1 := avoidingSeq_no_long_homogeneous k idx hmax hhom
      have hm_real : (m : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast hm_le
      linarith
  · rintro ⟨⟨patL, hpatL, hLinj, hLprop⟩, ⟨patR, hpatR, hRinj, hRprop⟩⟩
    let L : Equiv.Perm (Fin patL.1) := permOfInjective hLinj
    let R : Equiv.Perm (Fin patR.1) := permOfInjective hRinj
    have hLiso := isOrderIsomorphic_permOfInjective hLinj
    have hRiso := isOrderIsomorphic_permOfInjective hRinj
    refine hasMaxInducedEH_iff.mpr ⟨(4 : ℝ) ^ (-((patL.1 + patR.1 : ℕ) : ℤ)),
      hasMaxInducedEHWith_iff.mpr ⟨zpow_pos (by norm_num) _, ?_⟩⟩
    intro n a havoid
    have hnoL : ¬ ContainsMaxInducedPattern a L := fun h =>
      havoid patL hpatL ((IsOrderIsomorphic.containsMaxInducedPattern_iff_right hLiso).mpr h)
    have hnoR : ¬ ContainsMaxInducedPattern a R := fun h =>
      havoid patR hpatR ((IsOrderIsomorphic.containsMaxInducedPattern_iff_right hRiso).mpr h)
    rcases maxInduced_dichotomy L R
        ((IsOrderIsomorphic.hasLeftProperty_iff hLiso).mp hLprop)
        ((IsOrderIsomorphic.hasRightProperty_iff hRiso).mp hRprop) n a with h | h | h
    · exact (hnoL h).elim
    · exact (hnoR h).elim
    · exact h

/-- **Theorem `thm:indEHfam` (`v2`)**: A finite family `F` of patterns has the max-induced
Erdős–Hajnal property iff `F` contains a `132`-avoiding permutation pattern and a
`231`-avoiding permutation pattern. -/
theorem hasMaxInducedEH_iff_exists_132_231_avoiding (F : Finset (Σ m : ℕ, Fin m → ℕ)) :
    HasMaxInducedEH F ↔
      (∃ pat ∈ F, ∃ π : Equiv.Perm (Fin pat.1),
        IsOrderIsomorphic pat.2 π ∧ π.AvoidsPattern PatternPerm.perm132) ∧
      (∃ pat ∈ F, ∃ π : Equiv.Perm (Fin pat.1),
        IsOrderIsomorphic pat.2 π ∧ π.AvoidsPattern PatternPerm.perm231) := by
  rw [hasMaxInducedEH_iff_exists_left_right]
  refine and_congr ?_ ?_
  · constructor
    · rintro ⟨pat, hpat, hinj, hL⟩
      let π : Equiv.Perm (Fin pat.1) := permOfInjective hinj
      have hiso : IsOrderIsomorphic pat.2 π := isOrderIsomorphic_permOfInjective hinj
      exact ⟨pat, hpat, π, hiso, (hasLeftProperty_iff_avoidsPattern_perm132 π).mp
        ((IsOrderIsomorphic.hasLeftProperty_iff hiso).mp hL)⟩
    · rintro ⟨pat, hpat, π, hiso, h132⟩
      exact ⟨pat, hpat, (IsOrderIsomorphic.injective_iff hiso).mpr π.injective,
        (IsOrderIsomorphic.hasLeftProperty_iff hiso).mpr
          ((hasLeftProperty_iff_avoidsPattern_perm132 π).mpr h132)⟩
  · constructor
    · rintro ⟨pat, hpat, hinj, hR⟩
      let π : Equiv.Perm (Fin pat.1) := permOfInjective hinj
      have hiso : IsOrderIsomorphic pat.2 π := isOrderIsomorphic_permOfInjective hinj
      exact ⟨pat, hpat, π, hiso, (hasRightProperty_iff_avoidsPattern_perm231 π).mp
        ((IsOrderIsomorphic.hasRightProperty_iff hiso).mp hR)⟩
    · rintro ⟨pat, hpat, π, hiso, h231⟩
      exact ⟨pat, hpat, (IsOrderIsomorphic.injective_iff hiso).mpr π.injective,
        (IsOrderIsomorphic.hasRightProperty_iff hiso).mpr
          ((hasRightProperty_iff_avoidsPattern_perm231 π).mpr h231)⟩

/-! ### 5. Corollary `cor: maxEH`: Single Permutation Characterization -/

/-- **Corollary `cor: maxEH` (quantitative direction)**: Every permutation `P` with a unique
local minimum has the max-induced Erdős–Hajnal property with exponent `16 ^ (-|P|)`. -/
theorem perm_hasMaxInducedEHWith_of_hasUniqueLocalMin {m : ℕ} (P : Equiv.Perm (Fin m))
    (hP : HasUniqueLocalMin P) :
    HasMaxInducedEHWith {⟨m, fun i => (P i).val⟩} ((16 : ℝ) ^ (-(m : ℤ))) := by
  obtain ⟨hL, hR⟩ := (hasLeftProperty_and_hasRightProperty_iff_hasUniqueLocalMin P).mpr hP
  have hexp : (4 : ℝ) ^ (-((m + m : ℕ) : ℤ)) = (16 : ℝ) ^ (-(m : ℤ)) := by
    have h2 : (-((m + m : ℕ) : ℤ)) = (2 : ℤ) * (-(m : ℤ)) := by omega
    rw [h2, zpow_mul]
    norm_num
  refine hasMaxInducedEHWith_iff.mpr ⟨zpow_pos (by norm_num) _, ?_⟩
  intro n a havoid
  have hnoP : ¬ ContainsMaxInducedPattern a P := fun h =>
    havoid ⟨m, fun i => (P i).val⟩ (Finset.mem_singleton_self _)
      ((IsOrderIsomorphic.containsMaxInducedPattern_iff_right
        (isOrderIsomorphic_finVal P)).mpr h)
  rcases maxInduced_dichotomy P P hL hR n a with h | h | h
  · exact (hnoP h).elim
  · exact (hnoP h).elim
  · rw [hexp] at h; exact h

/-- **Corollary `cor: maxEH`**: A permutation `P` has the max-induced Erdős–Hajnal property
iff it has a unique local minimum. -/
theorem perm_hasMaxInducedEH_iff_hasUniqueLocalMin {m : ℕ} (P : Equiv.Perm (Fin m)) :
    HasMaxInducedEH {⟨m, fun i => (P i).val⟩} ↔ HasUniqueLocalMin P := by
  constructor
  · intro hEH
    obtain ⟨⟨patL, hpatL, -, hL⟩, ⟨patR, hpatR, -, hR⟩⟩ :=
      (hasMaxInducedEH_iff_exists_left_right _).mp hEH
    rw [Finset.mem_singleton] at hpatL hpatR
    subst hpatL; subst hpatR
    rw [← hasLeftProperty_and_hasRightProperty_iff_hasUniqueLocalMin]
    exact ⟨(IsOrderIsomorphic.hasLeftProperty_iff (isOrderIsomorphic_finVal P)).mp hL,
      (IsOrderIsomorphic.hasRightProperty_iff (isOrderIsomorphic_finVal P)).mp hR⟩
  · intro hP
    exact hasMaxInducedEH_iff.mpr
      ⟨(16 : ℝ) ^ (-(m : ℤ)), perm_hasMaxInducedEHWith_of_hasUniqueLocalMin P hP⟩

/-- A permutation `P` has a unique local minimum iff it is `{132, 231}`-avoiding. -/
theorem hasUniqueLocalMin_iff_avoidsPattern_132_231 {m : ℕ} (P : Equiv.Perm (Fin m)) :
    HasUniqueLocalMin P ↔
      P.AvoidsPattern PatternPerm.perm132 ∧ P.AvoidsPattern PatternPerm.perm231 := by
  rw [← hasLeftProperty_and_hasRightProperty_iff_hasUniqueLocalMin,
    hasLeftProperty_iff_avoidsPattern_perm132, hasRightProperty_iff_avoidsPattern_perm231]

/-- **Corollary `cor: maxEH` (`{132, 231}`-avoiding quantitative direction)**: Every
`{132, 231}`-avoiding permutation `P` has the max-induced Erdős–Hajnal property with exponent
`16 ^ (-|P|)`. -/
theorem perm_hasMaxInducedEHWith_of_avoidsPattern_132_231 {m : ℕ} (P : Equiv.Perm (Fin m))
    (h132 : P.AvoidsPattern PatternPerm.perm132) (h231 : P.AvoidsPattern PatternPerm.perm231) :
    HasMaxInducedEHWith {⟨m, fun i => (P i).val⟩} ((16 : ℝ) ^ (-(m : ℤ))) :=
  perm_hasMaxInducedEHWith_of_hasUniqueLocalMin P
    ((hasUniqueLocalMin_iff_avoidsPattern_132_231 P).mpr ⟨h132, h231⟩)

/-- **Corollary `cor: maxEH` (`{132, 231}`-avoiding characterization)**: A permutation `P` has
the max-induced Erdős–Hajnal property iff it is `{132, 231}`-avoiding. -/
theorem perm_hasMaxInducedEH_iff_avoidsPattern_132_231 {m : ℕ} (P : Equiv.Perm (Fin m)) :
    HasMaxInducedEH {⟨m, fun i => (P i).val⟩} ↔
      P.AvoidsPattern PatternPerm.perm132 ∧ P.AvoidsPattern PatternPerm.perm231 :=
  (perm_hasMaxInducedEH_iff_hasUniqueLocalMin P).trans
    (hasUniqueLocalMin_iff_avoidsPattern_132_231 P)

end Papers.arxiv_2202_14032

end
