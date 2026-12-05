import Theorems.CayleyBacharachTheorem.CB.Conic

/-!
# Cayley–Bacharach, prove-stage infrastructure: eight points impose independent conditions

Following M. Reid, *Undergraduate Algebraic Geometry*, §2: if eight distinct points have no four
on a line and no seven on a conic, the cubics through them form a pencil. We state it as: any three
cubics through the eight points are linearly dependent.
-/

namespace TuriMath.CayleyBacharachTheorem.CB

open MvPolynomial
open scoped Matrix Classical

variable {k : Type*} [Field k]

/-! ### Helpers -/

private lemma exists_fin_sub {ι : Type*} [LinearOrder ι] {s : Finset ι} {m : ℕ}
    (h : m ≤ s.card) : ∃ f : Fin m → ι, Function.Injective f ∧ ∀ j, f j ∈ s := by
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq h
  exact ⟨t.orderEmbOfFin htc, (t.orderEmbOfFin htc).injective,
    fun j => hts (Finset.orderEmbOfFin_mem t htc j)⟩

private lemma pind_comp {ι κ : Type*} {w : ι → Fin 3 → k} (hw : PInd w) {f : κ → ι}
    (hf : Function.Injective f) : PInd (w ∘ f) :=
  fun _ _ hij => hw _ _ (hf.ne hij)

private lemma pind_cons {m : ℕ} {w : Fin m → Fin 3 → k} (hw : PInd w) {x : Fin 3 → k}
    (hx : ∀ j, Ind x (w j)) : PInd (Fin.cons x w : Fin (m + 1) → Fin 3 → k) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact absurd rfl hij
    | succ j => simpa using hx j
  | succ i =>
    cases j using Fin.cases with
    | zero => simpa using (hx i).symm
    | succ j => simpa using hw i j (fun h => hij (by rw [h]))

private lemma pind_pair {a b : Fin 3 → k} (h : Ind a b) : PInd ![a, b] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simpa using h
  · simpa using h.symm
  · exact absurd rfl hij

private lemma three_le_card {ι : Type*} [Fintype ι] {p : ι → Prop} [DecidablePred p]
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : p a) (hb : p b) (hc : p c) :
    3 ≤ (Finset.univ.filter p).card := by
  have hsub : ({a, b, c} : Finset ι) ⊆ Finset.univ.filter p := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [*]
  calc 3 = ({a, b, c} : Finset ι).card := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    _ ≤ _ := Finset.card_le_card hsub

private lemma card_filter_comp_le {ι κ : Type*} [Fintype ι] [Fintype κ] {f : κ → ι}
    (hf : Function.Injective f) (p : ι → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i => p (f i)).card ≤ (Finset.univ.filter p).card :=
  Finset.card_le_card_of_injOn f (fun a ha => by simpa using ha) hf.injOn

private lemma exists_ne_zero_dot {n : ℕ} (u : Fin n → Fin (n + 1) → k) :
    ∃ e : Fin (n + 1) → k, e ≠ 0 ∧ ∀ i, u i ⬝ᵥ e = 0 := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
    Matrix.of (Fin.snoc (α := fun _ => Fin (n + 1) → k) u 0)
  have hdet : M.det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero (Fin.last n) (fun j => by simp [M])
  obtain ⟨e, he, hMe⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨e, he, fun i => ?_⟩
  have := congrFun hMe (Fin.castSucc i)
  simpa [M, Matrix.mulVec] using this

private lemma isHomogeneous_smul {F : MvPolynomial (Fin 3) k} {n : ℕ} (hF : F.IsHomogeneous n)
    (a : k) : (a • F).IsHomogeneous n := by
  rw [smul_eq_C_mul]; exact hF.C_mul a

private lemma exists_lin_ne_zero {H : MvPolynomial (Fin 3) k} (hH : H.IsHomogeneous 1)
    (h0 : H ≠ 0) : ∃ e, e ≠ 0 ∧ H = lin e := by
  obtain ⟨e, rfl⟩ := exists_lin_of_isHomogeneous_one hH
  refine ⟨e, fun he => h0 ?_, rfl⟩
  subst he; simp [lin]

private lemma dot_line (c a b : Fin 3 → k) (z : k) (ha : c ⬝ᵥ a = 0) (hb : c ⬝ᵥ b = 0) :
    c ⬝ᵥ (a + z • b) = 0 := by
  simp [dotProduct_add, ha, hb]

private lemma line_step [IsAlgClosed k] {n : ℕ} {G : MvPolynomial (Fin 3) k}
    (hG : G.IsHomogeneous (n + 1)) (hG0 : G ≠ 0) {c : Fin 3 → k} (hc : c ≠ 0)
    (w : Fin (n + 2) → Fin 3 → k) (hw : PInd w) (hwc : ∀ i, c ⬝ᵥ w i = 0)
    (hz : ∀ i, eval (w i) G = 0) :
    ∃ H : MvPolynomial (Fin 3) k, H.IsHomogeneous n ∧ H ≠ 0 ∧
      ∀ p, c ⬝ᵥ p ≠ 0 → eval p G = 0 → eval p H = 0 := by
  obtain ⟨H, hH, rfl⟩ := line_dvd hG hc w hw hwc hz
  refine ⟨H, hH, fun h => hG0 (by simp [h]), fun p hp hpG => ?_⟩
  simp only [eval_mul, eval_lin] at hpG
  exact (mul_eq_zero.mp hpG).resolve_left hp

/-- Five distinct points, no four collinear: any two conics through them are dependent. -/
theorem conic_five_dep [IsAlgClosed k] (T : Fin 5 → Fin 3 → k) (hT : PInd T)
    (h4 : ∀ c : Fin 3 → k, c ≠ 0 → (Finset.univ.filter fun i => c ⬝ᵥ T i = 0).card ≤ 3)
    {Q₁ Q₂ : MvPolynomial (Fin 3) k} (h₁ : Q₁.IsHomogeneous 2) (h₂ : Q₂.IsHomogeneous 2)
    (hv : ∀ i, eval (T i) Q₁ = 0 ∧ eval (T i) Q₂ = 0) :
    ∃ a b : k, (a ≠ 0 ∨ b ≠ 0) ∧ a • Q₁ + b • Q₂ = 0 := by
  by_contra hcon
  push Not at hcon
  have hT0 : ∀ j, T j ≠ 0 := fun j => by
    obtain ⟨j', hj'⟩ : ∃ j' : Fin 5, j ≠ j' := ⟨j + 1, by simp⟩
    exact (hT j j' hj').ne_zero_left
  have hG : ∀ w, ∃ G : MvPolynomial (Fin 3) k, G.IsHomogeneous 2 ∧ G ≠ 0 ∧
      (∀ i, eval (T i) G = 0) ∧ eval w G = 0 := by
    intro w
    obtain ⟨e, he, hew⟩ := exists_ne_zero_dot (n := 1) ![![eval w Q₁, eval w Q₂]]
    refine ⟨e 0 • Q₁ + e 1 • Q₂, (isHomogeneous_smul h₁ _).add (isHomogeneous_smul h₂ _),
      hcon _ _ ?_, fun i => ?_, ?_⟩
    · by_contra h
      push Not at h
      exact he (by ext j; fin_cases j <;> simp [h.1, h.2])
    · simp [smul_eval, (hv i).1, (hv i).2]
    · have := hew 0
      simp [dotProduct, Fin.sum_univ_two] at this
      simp [smul_eval]
      linear_combination this
  by_cases hline : ∃ c : Fin 3 → k, c ≠ 0 ∧ 3 ≤ (Finset.univ.filter fun i => c ⬝ᵥ T i = 0).card
  · obtain ⟨c, hc, h3⟩ := hline
    set s := Finset.univ.filter fun i => c ⬝ᵥ T i = 0 with hs
    have hs3 : s.card = 3 := le_antisymm (h4 c hc) h3
    have hsc : 2 ≤ sᶜ.card := by rw [Finset.card_compl, hs3]; simp
    obtain ⟨f, hf, hfs⟩ := exists_fin_sub h3
    obtain ⟨g, hg, hgs⟩ := exists_fin_sub hsc
    have hgc : ∀ j, c ⬝ᵥ T (g j) ≠ 0 := fun j h => by
      have := hgs j
      simp [hs, h] at this
    have hab : Ind (T (g 0)) (T (g 1)) := hT _ _ (hg.ne (by decide))
    set d := T (g 0) ⨯₃ T (g 1)
    have hd : d ≠ 0 := cross_ne_zero hab
    obtain ⟨w, hw⟩ := exists_eval_ne_zero (mul_ne_zero (lin_ne_zero hd) (lin_ne_zero hc))
    simp only [eval_mul, eval_lin] at hw
    obtain ⟨G, hG2, hG0, hGT, hGw⟩ := hG w
    obtain ⟨H, hH1, hH0, hH⟩ := line_step (n := 1) hG2 hG0 hc (T ∘ f) (pind_comp hT hf)
      (fun i => by have := hfs i; simp [hs] at this; exact this) (fun i => hGT _)
    obtain ⟨e, he, rfl⟩ := exists_lin_ne_zero hH1 hH0
    have h0 := hH _ (hgc 0) (hGT _)
    have h1 := hH _ (hgc 1) (hGT _)
    have hw' := hH w (right_ne_zero_of_mul hw) hGw
    simp only [eval_lin] at h0 h1 hw'
    exact left_ne_zero_of_mul hw (cross_dot_eq_zero_of he h0 h1 hw')
  · push Not at hline
    have h01 : Ind (T 0) (T 1) := hT 0 1 (by decide)
    obtain ⟨z, hz⟩ := exists_ind_on_line h01 T hT0
    set c := T 0 ⨯₃ T 1
    have hc : c ≠ 0 := cross_ne_zero h01
    have hcw : c ⬝ᵥ (T 0 + z • T 1) = 0 :=
      dot_line _ _ _ _ (cross_dot_left _ _) (cross_dot_right _ _)
    obtain ⟨G, hG2, hG0, hGT, hGw⟩ := hG (T 0 + z • T 1)
    obtain ⟨H, hH1, hH0, hH⟩ := line_step (n := 1) hG2 hG0 hc
      (Fin.cons (T 0 + z • T 1) ![T 0, T 1]) (pind_cons (pind_pair h01) (fun j => by
        fin_cases j
        · simpa using hz 0
        · simpa using hz 1))
      (fun i => by
        cases i using Fin.cases with
        | zero => simpa using hcw
        | succ j =>
          fin_cases j
          · simpa using cross_dot_left (T 0) (T 1)
          · simpa using cross_dot_right (T 0) (T 1))
      (fun i => by
        cases i using Fin.cases with
        | zero => simpa using hGw
        | succ j =>
          fin_cases j
          · simpa using hGT 0
          · simpa using hGT 1)
    obtain ⟨e, he, rfl⟩ := exists_lin_ne_zero hH1 hH0
    have hcT : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → c ⬝ᵥ T j ≠ 0 := fun j hj0 hj1 h => by
      have := three_le_card (p := fun i => c ⬝ᵥ T i = 0) (by decide : (0 : Fin 5) ≠ 1)
        (Ne.symm hj0) (Ne.symm hj1) (cross_dot_left _ _) (cross_dot_right _ _) h
      exact absurd (hline c hc) (not_lt.mpr this)
    have hk : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → e ⬝ᵥ T j = 0 := fun j hj0 hj1 => by
      simpa using hH _ (hcT j hj0 hj1) (hGT j)
    have h23 : Ind (T 2) (T 3) := hT 2 3 (by decide)
    have hcol := cross_dot_eq_zero_of he (hk 2 (by decide) (by decide))
      (hk 3 (by decide) (by decide)) (hk 4 (by decide) (by decide))
    have := three_le_card (p := fun i => (T 2 ⨯₃ T 3) ⬝ᵥ T i = 0) (by decide : (2 : Fin 5) ≠ 3)
      (by decide : (2 : Fin 5) ≠ 4) (by decide : (3 : Fin 5) ≠ 4) (cross_dot_left _ _)
      (cross_dot_right _ _) hcol
    exact absurd (hline _ (cross_ne_zero h23)) (not_lt.mpr this)

/-- **Eight points.** Eight distinct points with no four collinear and no seven on a conic:
any three cubics through them are linearly dependent. -/
theorem eight_points_dep [IsAlgClosed k] (S : Fin 8 → Fin 3 → k) (hS : PInd S)
    (h4 : ∀ c : Fin 3 → k, c ≠ 0 → (Finset.univ.filter fun i => c ⬝ᵥ S i = 0).card ≤ 3)
    (h7 : ∀ Q : MvPolynomial (Fin 3) k, Q.IsHomogeneous 2 → Q ≠ 0 →
      (Finset.univ.filter fun i => eval (S i) Q = 0).card ≤ 6)
    {F₁ F₂ F₃ : MvPolynomial (Fin 3) k} (h₁ : F₁.IsHomogeneous 3) (h₂ : F₂.IsHomogeneous 3)
    (h₃ : F₃.IsHomogeneous 3)
    (hv : ∀ i, eval (S i) F₁ = 0 ∧ eval (S i) F₂ = 0 ∧ eval (S i) F₃ = 0) :
    ∃ a b c : k, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ a • F₁ + b • F₂ + c • F₃ = 0 := by
  by_contra hcon
  push Not at hcon
  have hS0 : ∀ j, S j ≠ 0 := fun j => by
    obtain ⟨j', hj'⟩ : ∃ j' : Fin 8, j ≠ j' := ⟨j + 1, by simp⟩
    exact (hS j j' hj').ne_zero_left
  have hG : ∀ x y, ∃ G : MvPolynomial (Fin 3) k, G.IsHomogeneous 3 ∧ G ≠ 0 ∧
      (∀ i, eval (S i) G = 0) ∧ eval x G = 0 ∧ eval y G = 0 := by
    intro x y
    obtain ⟨e, he, hew⟩ := exists_ne_zero_dot (n := 2)
      ![![eval x F₁, eval x F₂, eval x F₃], ![eval y F₁, eval y F₂, eval y F₃]]
    refine ⟨e 0 • F₁ + e 1 • F₂ + e 2 • F₃,
      ((isHomogeneous_smul h₁ _).add (isHomogeneous_smul h₂ _)).add (isHomogeneous_smul h₃ _),
      hcon _ _ _ ?_, fun i => ?_, ?_, ?_⟩
    · by_contra h
      push Not at h
      exact he (by ext j; fin_cases j <;> simp [h.1, h.2.1, h.2.2])
    · simp [smul_eval, (hv i).1, (hv i).2.1, (hv i).2.2]
    · have := hew 0
      simp [dotProduct, Fin.sum_univ_three] at this
      simp [smul_eval]
      linear_combination this
    · have := hew 1
      simp [dotProduct, Fin.sum_univ_three] at this
      simp [smul_eval]
      linear_combination this
  by_cases hline : ∃ c : Fin 3 → k, c ≠ 0 ∧ 3 ≤ (Finset.univ.filter fun i => c ⬝ᵥ S i = 0).card
  · -- (A) a line through three of the points
    obtain ⟨c, hc, h3⟩ := hline
    set s := Finset.univ.filter fun i => c ⬝ᵥ S i = 0 with hs
    have hs3 : s.card = 3 := le_antisymm (h4 c hc) h3
    have hsc : 5 ≤ sᶜ.card := by rw [Finset.card_compl, hs3]; simp
    obtain ⟨f, hf, hfs⟩ := exists_fin_sub h3
    obtain ⟨g, hg, hgs⟩ := exists_fin_sub hsc
    have hfc : ∀ j, c ⬝ᵥ S (f j) = 0 := fun j => by have := hfs j; simpa [hs] using this
    have hgc : ∀ j, c ⬝ᵥ S (g j) ≠ 0 := fun j h => by
      have := hgs j
      simp [hs, h] at this
    set T := S ∘ g
    have hT : PInd T := pind_comp hS hg
    have hT4 : ∀ c : Fin 3 → k, c ≠ 0 → (Finset.univ.filter fun i => c ⬝ᵥ T i = 0).card ≤ 3 :=
      fun c hc => (card_filter_comp_le hg (fun i => c ⬝ᵥ S i = 0)).trans (h4 c hc)
    obtain ⟨y, hy, hyQ⟩ : ∃ y, c ⬝ᵥ y ≠ 0 ∧ ∀ H : MvPolynomial (Fin 3) k, H.IsHomogeneous 2 →
        (∀ i, eval (T i) H = 0) → eval y H = 0 → H = 0 := by
      by_cases hQ : ∃ Q₀ : MvPolynomial (Fin 3) k, Q₀.IsHomogeneous 2 ∧ Q₀ ≠ 0 ∧
          ∀ i, eval (T i) Q₀ = 0
      · obtain ⟨Q₀, hQ2, hQ0, hQT⟩ := hQ
        obtain ⟨y, hy⟩ := exists_eval_ne_zero (mul_ne_zero (lin_ne_zero hc) hQ0)
        simp only [eval_mul, eval_lin] at hy
        refine ⟨y, left_ne_zero_of_mul hy, fun H hH2 hHT hHy => ?_⟩
        obtain ⟨a, b, hab, habH⟩ := conic_five_dep T hT hT4 hH2 hQ2 (fun i => ⟨hHT i, hQT i⟩)
        have hey := congrArg (eval y) habH
        simp [smul_eval, hHy] at hey
        have hb : b = 0 := hey.resolve_right (right_ne_zero_of_mul hy)
        subst hb
        have ha : a ≠ 0 := hab.resolve_right (fun h => h rfl)
        simpa [ha] using habH
      · push Not at hQ
        obtain ⟨y, hy⟩ := exists_eval_ne_zero (lin_ne_zero hc)
        simp only [eval_lin] at hy
        refine ⟨y, hy, fun H hH2 hHT _ => ?_⟩
        by_contra hH0
        obtain ⟨i, hi⟩ := hQ H hH2 hH0
        exact hi (hHT i)
    have h01 : Ind (S (f 0)) (S (f 1)) := hS _ _ (hf.ne (by decide))
    obtain ⟨z, hz⟩ := exists_ind_on_line h01 S hS0
    set x := S (f 0) + z • S (f 1)
    have hcx : c ⬝ᵥ x = 0 := dot_line _ _ _ _ (hfc 0) (hfc 1)
    obtain ⟨G, hG3, hG0, hGS, hGx, hGy⟩ := hG x y
    obtain ⟨H, hH2, hH0, hH⟩ := line_step (n := 2) hG3 hG0 hc
      (Fin.cons x (S ∘ f)) (pind_cons (pind_comp hS hf) (fun j => hz _))
      (fun i => by
        cases i using Fin.cases with
        | zero => simpa using hcx
        | succ j => simpa using hfc j)
      (fun i => by
        cases i using Fin.cases with
        | zero => simpa using hGx
        | succ j => simpa using hGS (f j))
    exact hH0 (hyQ H hH2 (fun i => hH _ (hgc i) (hGS _)) (hH y hy hGy))
  push Not at hline
  by_cases hconic : ∃ Q : MvPolynomial (Fin 3) k, Q.IsHomogeneous 2 ∧ Q ≠ 0 ∧
      6 ≤ (Finset.univ.filter fun i => eval (S i) Q = 0).card
  · -- (B) an (irreducible) conic through six of the points
    obtain ⟨Q, hQ2, hQ0, h6⟩ := hconic
    set s := Finset.univ.filter fun i => eval (S i) Q = 0 with hs
    have hs6 : s.card = 6 := le_antisymm (h7 Q hQ2 hQ0) h6
    have hsc : 2 ≤ sᶜ.card := by rw [Finset.card_compl, hs6]; simp
    obtain ⟨f, hf, hfs⟩ := exists_fin_sub h6
    obtain ⟨g, hg, hgs⟩ := exists_fin_sub hsc
    have hfQ : ∀ j, eval (S (f j)) Q = 0 := fun j => by have := hfs j; simpa [hs] using this
    have hgQ : ∀ j, eval (S (g j)) Q ≠ 0 := fun j h => by
      have := hgs j
      simp [hs, h] at this
    have hirr : Irreducible Q := by
      by_contra hirr
      obtain ⟨a, b, ha, hb, rfl⟩ := conic_factor hQ2 hQ0 hirr
      have hsub : s ⊆ (Finset.univ.filter fun i => a ⬝ᵥ S i = 0) ∪
          (Finset.univ.filter fun i => b ⬝ᵥ S i = 0) := by
        intro i hi
        simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and, eval_mul, eval_lin,
          mul_eq_zero] at hi
        simpa using hi
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have := hline a ha
      have := hline b hb
      omega
    have h01 : Ind (S (f 0)) (S (f 1)) := hS _ _ (hf.ne (by decide))
    obtain ⟨x, hxQ, hx⟩ := conic_exists_pt hQ2 hirr h01 (hfQ 0) (hfQ 1) S hS0
    have hab : Ind (S (g 0)) (S (g 1)) := hS _ _ (hg.ne (by decide))
    set d := S (g 0) ⨯₃ S (g 1)
    have hd : d ≠ 0 := cross_ne_zero hab
    obtain ⟨y, hy⟩ := exists_eval_ne_zero (mul_ne_zero hQ0 (lin_ne_zero hd))
    simp only [eval_mul, eval_lin] at hy
    obtain ⟨G, hG3, hG0, hGS, hGx, hGy⟩ := hG x y
    have hdvd := conic_dvd hQ2 hirr hG3 (Fin.cons x (S ∘ f))
      (pind_cons (pind_comp hS hf) (fun j => hx _))
      (fun i => by
        cases i using Fin.cases with
        | zero => simpa using hxQ
        | succ j => simpa using hfQ j)
      (fun i => by
        cases i using Fin.cases with
        | zero => simpa using hGx
        | succ j => simpa using hGS (f j))
    obtain ⟨H, rfl⟩ := hdvd
    obtain ⟨H', hH'1, hH'⟩ := exists_isHomogeneous_cofactor (m := 2) (n := 1) hQ2 hG3
    rw [hH'] at hG0 hGS hGy
    have hH'0 : H' ≠ 0 := fun h => hG0 (by simp [h])
    obtain ⟨e, he, rfl⟩ := exists_lin_ne_zero hH'1 hH'0
    have hk : ∀ p, eval p Q ≠ 0 → eval p (Q * lin e) = 0 → e ⬝ᵥ p = 0 := fun p hp h => by
      simp only [eval_mul, eval_lin] at h
      exact (mul_eq_zero.mp h).resolve_left hp
    exact right_ne_zero_of_mul hy (cross_dot_eq_zero_of he (hk _ (hgQ 0) (hGS _))
      (hk _ (hgQ 1) (hGS _)) (hk _ (left_ne_zero_of_mul hy) hGy))
  · -- (C) general position
    push Not at hconic
    have h01 : Ind (S 0) (S 1) := hS 0 1 (by decide)
    obtain ⟨z, hz⟩ := exists_ind_on_line h01 S hS0
    set x := S 0 + z • S 1
    obtain ⟨z', hz'⟩ := exists_ind_on_line h01 (Fin.cons x S : Fin 9 → Fin 3 → k)
      (fun j => by
        cases j using Fin.cases with
        | zero => simpa using (hz 0).ne_zero_left
        | succ j => simpa using hS0 j)
    set y := S 0 + z' • S 1
    set c := S 0 ⨯₃ S 1
    have hc : c ≠ 0 := cross_ne_zero h01
    have hcx : c ⬝ᵥ x = 0 := dot_line _ _ _ _ (cross_dot_left _ _) (cross_dot_right _ _)
    have hcy : c ⬝ᵥ y = 0 := dot_line _ _ _ _ (cross_dot_left _ _) (cross_dot_right _ _)
    have hyx : Ind y x := by simpa using hz' 0
    have hyS : ∀ j, Ind y (S j) := fun j => by simpa using hz' j.succ
    obtain ⟨G, hG3, hG0, hGS, hGx, hGy⟩ := hG x y
    obtain ⟨H, hH2, hH0, hH⟩ := line_step (n := 2) hG3 hG0 hc
      (Fin.cons y (Fin.cons x ![S 0, S 1]))
      (pind_cons (pind_cons (pind_pair h01) (fun j => by
          fin_cases j
          · simpa using hz 0
          · simpa using hz 1))
        (fun j => by
          cases j using Fin.cases with
          | zero => simpa using hyx
          | succ j =>
            fin_cases j
            · simpa using hyS 0
            · simpa using hyS 1))
      (fun i => by
        cases i using Fin.cases with
        | zero => simpa using hcy
        | succ i =>
          cases i using Fin.cases with
          | zero => simpa using hcx
          | succ j =>
            fin_cases j
            · simpa using cross_dot_left (S 0) (S 1)
            · simpa using cross_dot_right (S 0) (S 1))
      (fun i => by
        cases i using Fin.cases with
        | zero => simpa using hGy
        | succ i =>
          cases i using Fin.cases with
          | zero => simpa using hGx
          | succ j =>
            fin_cases j
            · simpa using hGS 0
            · simpa using hGS 1)
    have hcS : ∀ j : Fin 8, j ≠ 0 → j ≠ 1 → c ⬝ᵥ S j ≠ 0 := fun j hj0 hj1 h => by
      have := three_le_card (p := fun i => c ⬝ᵥ S i = 0) (by decide : (0 : Fin 8) ≠ 1)
        (Ne.symm hj0) (Ne.symm hj1) (cross_dot_left _ _) (cross_dot_right _ _) h
      exact absurd (hline c hc) (not_lt.mpr this)
    have hsub : (Finset.univ.filter fun j : Fin 8 => j ≠ 0 ∧ j ≠ 1) ⊆
        Finset.univ.filter fun i => eval (S i) H = 0 := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hH _ (hcS j hj.1 hj.2) (hGS j)
    have h6 : (Finset.univ.filter fun j : Fin 8 => j ≠ 0 ∧ j ≠ 1).card = 6 := by decide
    have := (Finset.card_le_card hsub)
    have := hconic H hH2 hH0
    omega

end TuriMath.CayleyBacharachTheorem.CB
