import Mathlib

/-!
# Cayley–Bacharach, prove-stage infrastructure: basics

Points of `ℙ²(k)` are represented by vectors `Fin 3 → k`; two vectors are "distinct points" when
they are linearly independent (`Ind`). A line is the zero set of a linear form `lin c` (`c ≠ 0`).
-/

namespace TuriMath.CayleyBacharachTheorem.CB

open MvPolynomial
open scoped Matrix

variable {k : Type*} [Field k]

/-- `x, y` are linearly independent: as nonzero vectors they give distinct points of `ℙ²`. -/
def Ind (x y : Fin 3 → k) : Prop := ∀ a b : k, a • x + b • y = 0 → a = 0 ∧ b = 0

/-- A pairwise independent family (pairwise distinct points of `ℙ²`). -/
def PInd {ι : Type*} (w : ι → Fin 3 → k) : Prop := ∀ i j, i ≠ j → Ind (w i) (w j)

/-- The linear form `∑ cᵢ Xᵢ`. -/
noncomputable def lin (c : Fin 3 → k) : MvPolynomial (Fin 3) k := ∑ i, C (c i) * X i

/-! ### `Ind` -/

lemma Ind.ne_zero_left {x y : Fin 3 → k} (h : Ind x y) : x ≠ 0 := by
  intro hx
  have := (h 1 0 (by simp [hx])).1
  exact one_ne_zero this

lemma Ind.ne_zero_right {x y : Fin 3 → k} (h : Ind x y) : y ≠ 0 := by
  intro hy
  have := (h 0 1 (by simp [hy])).2
  exact one_ne_zero this

lemma Ind.symm {x y : Fin 3 → k} (h : Ind x y) : Ind y x := by
  intro a b hab
  have := h b a (by rw [add_comm]; exact hab)
  exact ⟨this.2, this.1⟩

/-- For nonzero vectors, independence is non-proportionality. -/
lemma ind_iff {x y : Fin 3 → k} (hx : x ≠ 0) : Ind x y ↔ ∀ c : k, y ≠ c • x := by
  constructor
  · intro h c hc
    have := (h c (-1) (by rw [hc]; simp)).2
    norm_num at this
  · intro h a b hab
    by_cases hb : b = 0
    · subst hb
      simp only [zero_smul, add_zero, smul_eq_zero] at hab
      exact ⟨hab.resolve_right hx, rfl⟩
    · exfalso
      apply h (-a / b)
      have : b • y = -(a • x) := eq_neg_of_add_eq_zero_right hab
      calc y = b⁻¹ • (b • y) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
        _ = (-a / b) • x := by rw [this, smul_neg, smul_smul, ← neg_smul]; congr 1; ring

lemma Ind.smul_left {x y : Fin 3 → k} (h : Ind x y) {c : k} (hc : c ≠ 0) : Ind (c • x) y := by
  intro a b hab
  have := h (a * c) b (by rw [mul_smul]; exact hab)
  exact ⟨(mul_eq_zero.1 this.1).resolve_right hc, this.2⟩

lemma Ind.smul_right {x y : Fin 3 → k} (h : Ind x y) {c : k} (hc : c ≠ 0) : Ind x (c • y) := by
  intro a b hab
  have := h a (b * c) (by rw [mul_smul]; exact hab)
  exact ⟨this.1, (mul_eq_zero.1 this.2).resolve_right hc⟩

/-! ### Linear forms -/

@[simp] lemma eval_lin (c x : Fin 3 → k) : eval x (lin c) = c ⬝ᵥ x := by
  simp [lin, dotProduct]

lemma isHomogeneous_lin (c : Fin 3 → k) : (lin c).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _

lemma lin_ne_zero {c : Fin 3 → k} (hc : c ≠ 0) : lin c ≠ 0 := by
  intro h
  apply hc
  funext i
  have := congrArg (eval (Pi.single i 1)) h
  simpa [eval_lin] using this

lemma exists_lin_of_isHomogeneous_one {f : MvPolynomial (Fin 3) k} (hf : f.IsHomogeneous 1) :
    ∃ c, f = lin c := by
  have hm : f ∈ homogeneousSubmodule (Fin 3) k 1 := hf
  rw [homogeneousSubmodule_one_eq_span_X, Submodule.mem_span_range_iff_exists_fun] at hm
  obtain ⟨c, hc⟩ := hm
  exact ⟨c, by rw [← hc, lin]; simp [smul_eq_C_mul]⟩

/-- A nonzero form of positive degree is not a unit. -/
lemma not_isUnit_of_isHomogeneous {f : MvPolynomial (Fin 3) k} {n : ℕ} (hf : f.IsHomogeneous n)
    (hn : n ≠ 0) : ¬ IsUnit f := by
  intro hu
  obtain ⟨r, hr, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).1 hu
  have h0 : (C r : MvPolynomial (Fin 3) k) ≠ 0 := by simpa using hr.ne_zero
  exact hn (hf.inj_right (isHomogeneous_C _ r) h0)

lemma irreducible_lin {c : Fin 3 → k} (hc : c ≠ 0) : Irreducible (lin c) := by
  have hne := lin_ne_zero hc
  refine ⟨not_isUnit_of_isHomogeneous (isHomogeneous_lin c) one_ne_zero, ?_⟩
  intro a b hab
  have ha : a ≠ 0 := by rintro rfl; simp at hab; exact hne hab
  have hb : b ≠ 0 := by rintro rfl; simp at hab; exact hne hab
  have hdeg := totalDegree_mul_of_isDomain ha hb
  rw [← hab, (isHomogeneous_lin c).totalDegree hne] at hdeg
  have unit_of : ∀ p : MvPolynomial (Fin 3) k, p ≠ 0 → p.totalDegree = 0 → IsUnit p := by
    intro p hp hp0
    rw [totalDegree_eq_zero_iff_eq_C] at hp0
    rw [hp0] at hp ⊢
    refine (isUnit_iff_eq_C_of_isReduced).2 ⟨_, ?_, rfl⟩
    exact isUnit_iff_ne_zero.2 (by rintro h; rw [h] at hp; simp at hp)
  rcases Nat.eq_zero_or_pos a.totalDegree with h | h
  · exact Or.inl (unit_of a ha h)
  · exact Or.inr (unit_of b hb (by omega))

/-! ### Cross products -/

lemma cross_ne_zero {a b : Fin 3 → k} (h : Ind a b) : a ⨯₃ b ≠ 0 := by
  exact (crossProduct_ne_zero_iff_linearIndependent).2
    (LinearIndependent.pair_iff.2 fun s t hst => h s t hst)

lemma cross_dot_left (a b : Fin 3 → k) : (a ⨯₃ b) ⬝ᵥ a = 0 := by
  rw [dotProduct_comm]; exact dot_self_cross a b

lemma cross_dot_right (a b : Fin 3 → k) : (a ⨯₃ b) ⬝ᵥ b = 0 := by
  rw [dotProduct_comm]; exact dot_cross_self a b

/-- If `a, b` are independent and `x` is coplanar with them, `x` is in their span. -/
lemma exists_eq_of_cross_dot {a b x : Fin 3 → k} (h : Ind a b) (hx : (a ⨯₃ b) ⬝ᵥ x = 0) :
    ∃ s t : k, x = s • a + t • b := by
  rw [dotProduct_comm, triple_product_eq_det] at hx
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hx
  have key : v 0 • x + v 1 • a + v 2 • b = 0 := by
    rw [← hv]; ext j; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  by_cases h0 : v 0 = 0
  · exfalso
    rw [h0, zero_smul, zero_add] at key
    obtain ⟨h1, h2⟩ := h (v 1) (v 2) key
    apply hv0; ext i; fin_cases i <;> simp [h0, h1, h2]
  · refine ⟨-(v 1 / v 0), -(v 2 / v 0), ?_⟩
    have : x = (v 0)⁻¹ • (v 0 • x) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
    rw [this, eq_neg_of_add_eq_zero_left (by rw [← key]; abel : v 0 • x + (v 1 • a + v 2 • b) = 0)]
    ext i; simp; field_simp; ring

/-- Three vectors killed by one nonzero linear form are coplanar. -/
lemma cross_dot_eq_zero_of {e a b x : Fin 3 → k} (he : e ≠ 0) (ha : e ⬝ᵥ a = 0)
    (hb : e ⬝ᵥ b = 0) (hx : e ⬝ᵥ x = 0) : (a ⨯₃ b) ⬝ᵥ x = 0 := by
  rw [dotProduct_comm, triple_product_eq_det]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨e, he, ?_⟩
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct_comm _ e, hx, ha, hb]

/-- The line `c ⬝ x = 0` through two independent points is their span. -/
lemma exists_eq_of_dot {c a b x : Fin 3 → k} (hc : c ≠ 0) (hab : Ind a b) (ha : c ⬝ᵥ a = 0)
    (hb : c ⬝ᵥ b = 0) (hx : c ⬝ᵥ x = 0) : ∃ s t : k, x = s • a + t • b :=
  exists_eq_of_cross_dot hab (cross_dot_eq_zero_of hc ha hb hx)

/-! ### Choosing points -/

/-- A nonzero polynomial over an infinite field has a non-root. -/
lemma exists_eval_ne_zero [Infinite k] {f : MvPolynomial (Fin 3) k} (hf : f ≠ 0) :
    ∃ x, eval x f ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hf (MvPolynomial.funext fun x => by simp [h x])

/-- A line `a + z b` has a point distinct from finitely many given points. -/
lemma exists_ind_on_line [Infinite k] {a b : Fin 3 → k} (hab : Ind a b) {m : ℕ}
    (s : Fin m → Fin 3 → k) (hs : ∀ j, s j ≠ 0) : ∃ z : k, ∀ j, Ind (a + z • b) (s j) := by
  have hsub : ∀ j, {z : k | ¬ Ind (a + z • b) (s j)}.Subsingleton := by
    intro j z₁ h₁ z₂ h₂
    simp only [Set.mem_ofPred_eq] at h₁ h₂
    have bad : ∀ z : k, ¬ Ind (a + z • b) (s j) → ∃ c : k, c ≠ 0 ∧ a + z • b = c • s j := by
      intro z hz
      have : ¬ Ind (s j) (a + z • b) := fun h => hz h.symm
      rw [ind_iff (hs j)] at this
      push Not at this
      obtain ⟨c, hc⟩ := this
      refine ⟨c, ?_, hc⟩
      rintro rfl
      rw [zero_smul] at hc
      have := (hab 1 z (by rw [one_smul]; exact hc)).1
      exact one_ne_zero this
    obtain ⟨c₁, hc₁, e₁⟩ := bad z₁ h₁
    obtain ⟨c₂, hc₂, e₂⟩ := bad z₂ h₂
    have key : (c₂ - c₁) • a + (c₂ * z₁ - c₁ * z₂) • b = 0 := by
      have : c₂ • (a + z₁ • b) - c₁ • (a + z₂ • b) = 0 := by
        rw [e₁, e₂, smul_smul, smul_smul, mul_comm, sub_self]
      rw [← this]; simp only [smul_add, smul_smul, sub_smul]; abel
    obtain ⟨h1, h2⟩ := hab _ _ key
    have hc : c₂ = c₁ := sub_eq_zero.1 h1
    rw [hc] at h2
    have : c₁ * (z₁ - z₂) = 0 := by linear_combination h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hc₁)
  have hfin : (⋃ j, {z : k | ¬ Ind (a + z • b) (s j)}).Finite :=
    Set.finite_iUnion fun j => (hsub j).finite
  obtain ⟨z, hz⟩ := hfin.exists_notMem
  refine ⟨z, fun j => ?_⟩
  by_contra h
  exact hz (Set.mem_iUnion.2 ⟨j, h⟩)

/-! ### Restriction of a form to a curve given by polynomials -/

/-- Substituting polynomials of degree `≤ m` into a form of degree `n` gives degree `≤ n * m`. -/
lemma natDegree_aeval_le {n m : ℕ} {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous n)
    (g : Fin 3 → Polynomial k) (hg : ∀ i, (g i).natDegree ≤ m) :
    (aeval g F).natDegree ≤ n * m := by
  rw [aeval_def, eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  have hd3 : ∑ i, d i = n := by
    have := hF (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h0 : (algebraMap k (Polynomial k) (F.coeff d)).natDegree = 0 := Polynomial.natDegree_C _
  rw [h0, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, ((g i) ^ d i).natDegree ≤ ∑ i, d i * m := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (Polynomial.natDegree_pow_le).trans ?_
        exact Nat.mul_le_mul_left _ (hg i)
    _ = n * m := by rw [← Finset.sum_mul, hd3]

lemma eval_aeval (F : MvPolynomial (Fin 3) k) (g : Fin 3 → Polynomial k) (z : k) :
    (aeval g F).eval z = eval (fun i => (g i).eval z) F := by
  have : (Polynomial.evalRingHom z).comp (aeval g : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k).toRingHom
      = (eval (fun i => (g i).eval z) : MvPolynomial (Fin 3) k →+* k) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  exact congrArg (fun f => f F) this

/-! ### Lines -/

/-- A form of degree `n` vanishing at `n + 1` distinct points of a line vanishes on the line. -/
theorem line_vanish [Infinite k] {n : ℕ} {G : MvPolynomial (Fin 3) k} (hG : G.IsHomogeneous n)
    {a b : Fin 3 → k} (_hab : Ind a b) (w : Fin (n + 1) → Fin 3 → k) (hw : PInd w)
    (hwl : ∀ i, ∃ s t : k, w i = s • a + t • b) (hz : ∀ i, eval (w i) G = 0) :
    ∀ s t : k, eval (s • a + t • b) G = 0 := by
  classical
  -- restriction of `G` to a chart `u + z • v` is a polynomial of degree `≤ n`
  have hpoly : ∀ u v : Fin 3 → k, ∃ h : Polynomial k, h.natDegree ≤ n ∧
      ∀ z, h.eval z = eval (u + z • v) G := by
    intro u v
    refine ⟨aeval (fun i => Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X) G, ?_, ?_⟩
    · have := natDegree_aeval_le hG (m := 1)
        (fun i => Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X) (fun i => by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
      simpa using this
    · intro z; rw [eval_aeval]; exact congrArg (fun x => eval x G) (funext fun i => by simp; ring)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hc : ∀ x, eval x G = eval 0 G := fun x => by
      have := hG.eval_smul (0 : k) x
      simpa using this.symm
    intro s t; rw [hc, ← hc (w 0)]; exact hz 0
  have hwne : ∀ i, w i ≠ 0 := by
    intro i
    by_cases hi : i = 0
    · exact (hw i 1 (by rw [hi]; exact (Fin.ext_iff.not.2 (by simp; omega)))).ne_zero_left
    · exact (hw i 0 hi).ne_zero_left
  choose s t hst using hwl
  have ht : ∀ i, s i = 0 → t i ≠ 0 := by
    intro i hs ht0; apply hwne i; rw [hst i, hs, ht0]; simp
  have hdet : ∀ i j, i ≠ j → s i * t j ≠ s j * t i := by
    intro i j hij h
    have h1 := hw i j hij (t j) (-t i) (by
      rw [hst i, hst j]; ext x; simp; linear_combination (a x) * h)
    have h2 := hw i j hij (s j) (-s i) (by
      rw [hst i, hst j]; ext x; simp; linear_combination (-(b x)) * h)
    apply hwne i; rw [hst i]
    have hs0 : s i = 0 := by simpa using h2.2
    have ht0 : t i = 0 := by simpa using h1.2
    simp [hs0, ht0]
  obtain ⟨μ, hμ⟩ := Infinite.exists_notMem_finset
    (Finset.univ.image (fun i : Fin (n + 1) => -t i / s i))
  have hne : ∀ i, t i + μ * s i ≠ 0 := by
    intro i h
    by_cases hs : s i = 0
    · exact ht i hs (by simpa [hs] using h)
    · apply hμ
      refine Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩
      field_simp; linear_combination -h
  set u := a - μ • b with hu
  -- `G` vanishes on the chart `b + z • u`
  obtain ⟨h₁, hdeg₁, hev₁⟩ := hpoly b u
  have hzero₁ : h₁ = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero h₁
      (f := fun i => s i / (t i + μ * s i)) ?_ (fun i => ?_) (by simp; omega)
    · intro i j hij
      by_contra hne'
      apply hdet i j hne'
      simp only at hij
      rw [div_eq_div_iff (hne i) (hne j)] at hij
      linear_combination hij
    · rw [hev₁]
      have hw' : w i = (t i + μ * s i) • (b + (s i / (t i + μ * s i)) • u) := by
        rw [hst i, hu]; ext x
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        have key : (t i + μ * s i) * (s i / (t i + μ * s i)) = s i := by field_simp [hne i]
        linear_combination (-(a x - μ * b x)) * key
      have := hz i
      rw [hw', hG.eval_smul] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (hne i))
  have hb : ∀ z : k, eval (b + z • u) G = 0 := fun z => by rw [← hev₁, hzero₁]; simp
  -- and at `u` (the point at infinity of that chart)
  obtain ⟨h₂, -, hev₂⟩ := hpoly u b
  have hzero₂ : h₂ = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := {0}ᶜ) (fun z hz => ?_) (Set.finite_singleton 0).infinite_compl
    have hz0 : z ≠ 0 := hz
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hev₂]
    have : u + z • b = z • (b + z⁻¹ • u) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hz0, one_smul, add_comm]
    rw [this, hG.eval_smul, hb, mul_zero]
  have hu0 : eval u G = 0 := by
    have := hev₂ 0; rw [hzero₂] at this; simpa using this.symm
  intro s' t'
  have hsplit : s' • a + t' • b = s' • u + (t' + μ * s') • b := by
    rw [hu]; ext x; simp; ring
  rw [hsplit]
  by_cases hT : t' + μ * s' = 0
  · rw [hT, zero_smul, add_zero, hG.eval_smul, hu0, mul_zero]
  · have : s' • u + (t' + μ * s') • b = (t' + μ * s') • (b + (s' / (t' + μ * s')) • u) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hT, add_comm]
    rw [this, hG.eval_smul, hb, mul_zero]

/-- Nullstellensatz: an irreducible polynomial divides everything vanishing on its zeros. -/
theorem dvd_of_vanish [IsAlgClosed k] {f g : MvPolynomial (Fin 3) k} (hf : Irreducible f)
    (h : ∀ x, eval x f = 0 → eval x g = 0) : f ∣ g := by
  have hp : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.1 hf
  have hI : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  have hg : g ∈ vanishingIdeal k (zeroLocus k (Ideal.span {f})) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    have hfx := hx f (Ideal.subset_span rfl)
    exact h x hfx
  rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical] at hg
  exact Ideal.mem_span_singleton.1 hg

/-- If `f * H` is homogeneous, `H` can be replaced by a homogeneous cofactor. -/
theorem exists_isHomogeneous_cofactor {f H : MvPolynomial (Fin 3) k} {m n : ℕ}
    (hf : f.IsHomogeneous m) (hfH : (f * H).IsHomogeneous (m + n)) :
    ∃ H', H'.IsHomogeneous n ∧ f * H = f * H' := by
  classical
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := k)
  refine ⟨homogeneousComponent n H, homogeneousComponent_isHomogeneous n H, ?_⟩
  have h1 : homogeneousComponent (m + n) (f * H) = f * H := homogeneousComponent_eq_self hfH
  have h2 := DirectSum.coe_decompose_mul_of_left_mem_of_le (𝒜 := homogeneousSubmodule (Fin 3) k)
    (b := H) (n := m + n) (show f ∈ homogeneousSubmodule (Fin 3) k m from hf) (Nat.le_add_right m n)
  rw [Nat.add_sub_cancel_left] at h2
  have e1 : ((DirectSum.decompose (homogeneousSubmodule (Fin 3) k) (f * H)) (m + n) :
      MvPolynomial (Fin 3) k) = homogeneousComponent (m + n) (f * H) :=
    decomposition.decompose'_apply _ _
  have e2 : ((DirectSum.decompose (homogeneousSubmodule (Fin 3) k) H) n :
      MvPolynomial (Fin 3) k) = homogeneousComponent n H :=
    decomposition.decompose'_apply _ _
  rw [e1, e2, h1] at h2
  exact h2

/-- A form of degree `n + 1` vanishing at `n + 2` distinct points of the line `c ⬝ x = 0` is
divisible by the linear form, with a form of degree `n` as cofactor. -/
theorem line_dvd [IsAlgClosed k] {n : ℕ} {G : MvPolynomial (Fin 3) k}
    (hG : G.IsHomogeneous (n + 1)) {c : Fin 3 → k} (hc : c ≠ 0)
    (w : Fin (n + 2) → Fin 3 → k) (hw : PInd w) (hwc : ∀ i, c ⬝ᵥ w i = 0)
    (hz : ∀ i, eval (w i) G = 0) : ∃ H, H.IsHomogeneous n ∧ G = lin c * H := by
  have hw01 : Ind (w 0) (w 1) := hw 0 1 (by simp)
  have hvan : ∀ x, eval x (lin c) = 0 → eval x G = 0 := by
    intro x hx
    rw [eval_lin] at hx
    obtain ⟨s, t, rfl⟩ := exists_eq_of_dot hc hw01 (hwc 0) (hwc 1) hx
    exact line_vanish hG hw01 w hw
      (fun i => exists_eq_of_dot hc hw01 (hwc 0) (hwc 1) (hwc i)) hz s t
  obtain ⟨H, hH⟩ := dvd_of_vanish (irreducible_lin hc) hvan
  have hG' : (lin c * H).IsHomogeneous (1 + n) := by rw [← hH, add_comm]; exact hG
  obtain ⟨H', hH', e⟩ := exists_isHomogeneous_cofactor (isHomogeneous_lin c) hG'
  exact ⟨H', hH', hH.trans e⟩

end TuriMath.CayleyBacharachTheorem.CB
