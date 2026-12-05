import Theorems.CayleyBacharachTheorem.CB.Basic

/-!
# Cayley–Bacharach, prove-stage infrastructure: conics

A conic is a form `Q` of degree 2. `polar Q u v` is its polarization. The main results are
* `conic_factor`: a reducible nonzero conic is a product of two linear forms;
* `conic_dvd`: an irreducible conic sharing 7 distinct points with a cubic divides it
  (Bézout-free: parametrize the conic by lines through one of the points);
* `conic_exists_pt`: an irreducible conic with two points has points outside any finite set.
-/

namespace TuriMath.CayleyBacharachTheorem.CB

open MvPolynomial
open scoped Matrix

variable {k : Type*} [Field k]

/-- Polarization of `Q`. -/
noncomputable def polar (Q : MvPolynomial (Fin 3) k) (u v : Fin 3 → k) : k :=
  eval (u + v) Q - eval u Q - eval v Q

private lemma mono2 (d : Fin 3 →₀ ℕ) (hd : d 0 + d 1 + d 2 = 2) :
    ∃ a b : Fin 3, ∀ x : Fin 3 → k, ∏ i, x i ^ d i = x a * x b := by
  simp only [Fin.prod_univ_three]
  have h0 : d 0 ≤ 2 := by omega
  have h1 : d 1 ≤ 2 := by omega
  have h2 : d 2 = 2 - d 0 - d 1 := by omega
  rw [h2]
  interval_cases h : d 0 <;> interval_cases h' : d 1 
  all_goals try (exfalso; omega)
  all_goals first
    | (refine ⟨2, 2, fun x => ?_⟩; ring1)
    | (refine ⟨1, 2, fun x => ?_⟩; ring1)
    | (refine ⟨1, 1, fun x => ?_⟩; ring1)
    | (refine ⟨0, 2, fun x => ?_⟩; ring1)
    | (refine ⟨0, 1, fun x => ?_⟩; ring1)
    | (refine ⟨0, 0, fun x => ?_⟩; ring1)

private lemma deg2 {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) {d : Fin 3 →₀ ℕ}
    (hd : d ∈ Q.support) : d 0 + d 1 + d 2 = 2 := by
  have := hQ.degree_eq_sum_deg_support hd
  rw [Finset.sum_subset (Finset.subset_univ d.support) (fun i _ hi => by simpa using hi),
    Fin.sum_univ_three] at this
  omega

private lemma eval_sum (Q : MvPolynomial (Fin 3) k) (x : Fin 3 → k) :
    eval x Q = ∑ d ∈ Q.support, Q.coeff d * ∏ i, x i ^ d i := eval_eq' x Q

theorem conic_expand {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) (s t : k)
    (u v : Fin 3 → k) :
    eval (s • u + t • v) Q = s ^ 2 * eval u Q + s * t * polar Q u v + t ^ 2 * eval v Q := by
  simp only [polar, eval_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨a, b, h⟩ := mono2 (k := k) d (deg2 hQ hd)
  simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem polar_symm (Q : MvPolynomial (Fin 3) k) (u v : Fin 3 → k) : polar Q u v = polar Q v u := by
  simp only [polar, add_comm u v]; ring

theorem polar_add_right {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) (u v w : Fin 3 → k) :
    polar Q u (v + w) = polar Q u v + polar Q u w := by
  simp only [polar, eval_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨a, b, h⟩ := mono2 (k := k) d (deg2 hQ hd)
  simp only [h, Pi.add_apply]
  ring

theorem polar_smul_right {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) (u v : Fin 3 → k)
    (c : k) : polar Q u (c • v) = c * polar Q u v := by
  simp only [polar, eval_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨a, b, h⟩ := mono2 (k := k) d (deg2 hQ hd)
  simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem polar_self {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) (u : Fin 3 → k) :
    polar Q u u = 2 * eval u Q := by
  simp only [polar, eval_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨a, b, h⟩ := mono2 (k := k) d (deg2 hQ hd)
  simp only [h, Pi.add_apply]
  ring

private lemma lin_zero : lin (0 : Fin 3 → k) = 0 := by simp [lin]

private lemma factor_aux {Q x y : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) (h0 : Q ≠ 0)
    (hxy : Q = x * y) (hx1 : x.totalDegree = 1) (hcx : constantCoeff x = 0) :
    ∃ a b : Fin 3 → k, a ≠ 0 ∧ b ≠ 0 ∧ Q = lin a * lin b := by
  have hxh : x.IsHomogeneous 1 := by
    intro d hd
    have h1 : d.degree ≤ 1 := by
      have := le_totalDegree (mem_support_iff.mpr hd)
      rw [hx1] at this
      rw [Finsupp.degree_apply]
      simpa [Finsupp.sum] using this
    have h2 : d.degree ≠ 0 := by
      intro h
      rw [Finsupp.degree_eq_zero_iff] at h
      subst h
      exact hd (by simpa [constantCoeff_eq] using hcx)
    have : d.degree = 1 := by omega
    rw [Finsupp.degree_eq_weight_one] at this
    exact this
  obtain ⟨y', hy', hyy⟩ := exists_isHomogeneous_cofactor (m := 1) (n := 1) hxh (hxy ▸ hQ)
  obtain ⟨a, rfl⟩ := exists_lin_of_isHomogeneous_one hxh
  obtain ⟨b, rfl⟩ := exists_lin_of_isHomogeneous_one hy'
  refine ⟨a, b, ?_, ?_, hxy.trans hyy⟩
  · rintro rfl; apply h0; rw [hxy, lin_zero, zero_mul]
  · rintro rfl; apply h0; rw [hxy, hyy, lin_zero, mul_zero]

private lemma one_le_totalDegree {x : MvPolynomial (Fin 3) k} (hx : x ≠ 0) (hu : ¬ IsUnit x) :
    1 ≤ x.totalDegree := by
  by_contra h
  push Not at h
  have h0 : x.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  apply hu
  rw [h0]
  refine (isUnit_iff_ne_zero.mpr ?_).map C
  intro hc; apply hx; rw [h0, hc, map_zero]

/-- A nonzero conic that is not irreducible is a product of two lines. -/
theorem conic_factor {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) (h0 : Q ≠ 0)
    (hirr : ¬ Irreducible Q) : ∃ a b : Fin 3 → k, a ≠ 0 ∧ b ≠ 0 ∧ Q = lin a * lin b := by
  have hnu := not_isUnit_of_isHomogeneous hQ (by norm_num)
  rw [irreducible_iff] at hirr
  push Not at hirr
  obtain ⟨x, y, hxy, hx, hy⟩ := hirr hnu
  have hx0 : x ≠ 0 := by rintro rfl; exact h0 (by rw [hxy, zero_mul])
  have hy0 : y ≠ 0 := by rintro rfl; exact h0 (by rw [hxy, mul_zero])
  have hdeg : x.totalDegree + y.totalDegree = 2 := by
    rw [← totalDegree_mul_of_isDomain hx0 hy0, ← hxy, hQ.totalDegree h0]
  have h1 := one_le_totalDegree hx0 hx
  have h2 := one_le_totalDegree hy0 hy
  have hc : constantCoeff Q = 0 := by
    rw [constantCoeff_eq]
    exact hQ.coeff_eq_zero (by simp)
  rw [hxy, map_mul, mul_eq_zero] at hc
  rcases hc with hc | hc
  · exact factor_aux hQ h0 hxy (by omega) hc
  · exact factor_aux hQ h0 (hxy.trans (mul_comm x y)) (by omega) hc

/-- Two distinct points of an irreducible conic have nonzero polar pairing (otherwise the line
through them would lie on the conic). -/
theorem polar_ne_zero [IsAlgClosed k] {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2)
    (hirr : Irreducible Q) {P r : Fin 3 → k} (hPr : Ind P r) (hP : eval P Q = 0)
    (hr : eval r Q = 0) : polar Q P r ≠ 0 := by
  intro h
  have hc := cross_ne_zero hPr
  have hv : ∀ x, eval x (lin (P ⨯₃ r)) = 0 → eval x Q = 0 := by
    intro x hx
    rw [eval_lin] at hx
    obtain ⟨s, t, rfl⟩ := exists_eq_of_dot hc hPr (cross_dot_left P r) (cross_dot_right P r) hx
    rw [conic_expand hQ, hP, hr, h]; ring
  obtain ⟨H, hH⟩ := dvd_of_vanish (irreducible_lin hc) hv
  rcases hirr.isUnit_or_isUnit hH with hu | hu
  · exact not_isUnit_of_isHomogeneous (isHomogeneous_lin _) one_ne_zero hu
  · obtain ⟨H', hH', hHH⟩ := exists_isHomogeneous_cofactor (m := 1) (n := 1)
      (isHomogeneous_lin (P ⨯₃ r)) (hH ▸ hQ)
    have := mul_left_cancel₀ (lin_ne_zero hc) hHH
    subst this
    exact not_isUnit_of_isHomogeneous hH' one_ne_zero hu

/-- Three distinct points of an irreducible conic are not collinear. -/
theorem conic_not_collinear [IsAlgClosed k] {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2)
    (hirr : Irreducible Q) {a b c : Fin 3 → k} (hab : Ind a b) (hac : Ind a c) (hbc : Ind b c)
    (ha : eval a Q = 0) (hb : eval b Q = 0) (hc : eval c Q = 0) : (a ⨯₃ b) ⬝ᵥ c ≠ 0 := by
  intro h
  obtain ⟨s, t, rfl⟩ := exists_eq_of_cross_dot hab h
  rw [conic_expand hQ, ha, hb] at hc
  have hp := polar_ne_zero hQ hirr hab ha hb
  have hs : s ≠ 0 := by
    rintro rfl
    have := (hbc t (-1) (by simp)).2
    norm_num at this
  have ht : t ≠ 0 := by
    rintro rfl
    have := (hac s (-1) (by simp)).2
    norm_num at this
  have : s * t * polar Q a b = 0 := by linear_combination hc
  simp [hs, ht, hp] at this

private lemma polar_eq_dot {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) (u v : Fin 3 → k) :
    polar Q u v = (fun i => polar Q u (Pi.single i 1)) ⬝ᵥ v := by
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [polar_add_right hQ, polar_add_right hQ, polar_smul_right hQ, polar_smul_right hQ,
    polar_smul_right hQ]
  simp only [dotProduct, Fin.sum_univ_three]
  ring

private lemma ind_of_polar {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) {P d : Fin 3 → k}
    (hP0 : P ≠ 0) (hP : eval P Q = 0) (hd : polar Q P d ≠ 0) : Ind P d := by
  intro a b h
  have h1 := congrArg (polar Q P) h
  rw [polar_add_right hQ, polar_smul_right hQ, polar_smul_right hQ, polar_self hQ, hP] at h1
  have hb : b = 0 := by
    have : b * polar Q P d = 0 := by
      have h2 : polar Q P 0 = 0 := by simpa using polar_smul_right hQ P 0 (0 : k)
      rw [h2] at h1; linear_combination h1
    simpa [hd] using this
  subst hb
  simp only [zero_smul, add_zero, smul_eq_zero] at h
  exact ⟨h.resolve_right hP0, rfl⟩

private lemma decomp3 (P x w v : Fin 3 → k) :
    ((P ⨯₃ x) ⬝ᵥ w) • v = ((x ⨯₃ w) ⬝ᵥ v) • P + ((P ⨯₃ v) ⬝ᵥ w) • x + ((P ⨯₃ x) ⬝ᵥ v) • w := by
  ext i; fin_cases i <;>
    simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

private lemma phi_span {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2) {P r : Fin 3 → k}
    (hP : eval P Q = 0) (hr : eval r Q = 0) (μ ν : k) :
    eval (μ • r + ν • P) Q • P - polar Q P (μ • r + ν • P) • (μ • r + ν • P) =
      (-(μ ^ 2 * polar Q P r)) • r := by
  rw [conic_expand hQ, hr, hP, polar_add_right hQ, polar_smul_right hQ, polar_smul_right hQ,
    polar_self hQ, hP, polar_symm Q r P]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

private lemma eval_zero_of_smul {F : MvPolynomial (Fin 3) k} (hF : F.IsHomogeneous 3)
    {v : Fin 3 → k} (hv : eval v F = 0) (c : k) : eval (c • v) F = 0 := by
  rw [hF.eval_smul, hv, mul_zero]

/-- **Conic lemma.** An irreducible conic and a cubic with 7 distinct common points: the conic
divides the cubic. -/
theorem conic_dvd [IsAlgClosed k] {Q F : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2)
    (hirr : Irreducible Q) (hF : F.IsHomogeneous 3) (r : Fin 7 → Fin 3 → k) (hr : PInd r)
    (hrQ : ∀ i, eval (r i) Q = 0) (hrF : ∀ i, eval (r i) F = 0) : Q ∣ F := by
  classical
  apply dvd_of_vanish hirr
  intro x hx
  have hr0 : ∀ i, r i ≠ 0 := by
    intro i
    by_cases hi : i = 0
    · subst hi; exact (hr 0 1 (by decide)).ne_zero_left
    · exact (hr i 0 hi).ne_zero_left
  by_cases hx0 : x = 0
  · subst hx0
    simpa using eval_zero_of_smul hF (hrF 0) 0
  by_cases hspan : ∃ i, ∃ c : k, x = c • r i
  · obtain ⟨i, c, rfl⟩ := hspan
    exact eval_zero_of_smul hF (hrF i) c
  push Not at hspan
  have hxi : ∀ i, Ind (r i) x := fun i => (ind_iff (hr0 i)).mpr (hspan i)
  set P := r 0 with hPdef
  have hP : eval P Q = 0 := hrQ 0
  have hPj : ∀ j, j ≠ 0 → Ind P (r j) := fun j hj => hr 0 j (Ne.symm hj)
  -- choose `w`
  set ℓ : Fin 3 → k := fun i => polar Q P (Pi.single i 1) with hℓ
  have hpx : polar Q P x ≠ 0 := polar_ne_zero hQ hirr (hxi 0) hP hx
  have hℓ0 : ℓ ≠ 0 := by
    intro h
    apply hpx
    rw [polar_eq_dot hQ, ← hℓ, h, zero_dotProduct]
  set g : Fin 7 → MvPolynomial (Fin 3) k :=
    fun j => if j = 0 then 1 else lin (P ⨯₃ r j) with hg
  have hf : lin ℓ * lin (P ⨯₃ x) * ∏ j, g j ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (lin_ne_zero hℓ0) (lin_ne_zero (cross_ne_zero (hxi 0))))
      (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    simp only [hg]
    split_ifs with h
    · exact one_ne_zero
    · exact lin_ne_zero (cross_ne_zero (hPj j h))
  obtain ⟨w, hw⟩ := exists_eval_ne_zero hf
  rw [map_mul, map_mul, map_prod, mul_ne_zero_iff, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff] at hw
  obtain ⟨⟨hw1, hw2⟩, hw3⟩ := hw
  have hpw : polar Q P w ≠ 0 := by rwa [polar_eq_dot hQ, ← hℓ, ← eval_lin]
  rw [eval_lin] at hw2
  set D := (P ⨯₃ x) ⬝ᵥ w with hD
  have hα : ∀ j, j ≠ 0 → (P ⨯₃ r j) ⬝ᵥ w ≠ 0 := by
    intro j hj
    have := hw3 j (Finset.mem_univ _)
    simpa [hg, hj] using this
  -- the parametrization
  set Φv : k → Fin 3 → k := fun z =>
    eval (x + z • w) Q • P - polar Q P (x + z • w) • (x + z • w) with hΦv
  have hpd : ∀ z, polar Q P (x + z • w) = polar Q P x + z * polar Q P w := by
    intro z; rw [polar_add_right hQ, polar_smul_right hQ]
  have hQd : ∀ z, eval (x + z • w) Q = eval x Q + z * polar Q x w + z ^ 2 * eval w Q := by
    intro z; simpa using conic_expand hQ 1 z x w
  set gp : Fin 3 → Polynomial k := fun i =>
    (Polynomial.C (eval x Q) + Polynomial.C (polar Q x w) * Polynomial.X +
        Polynomial.C (eval w Q) * Polynomial.X ^ 2) * Polynomial.C (P i) -
      (Polynomial.C (polar Q P x) + Polynomial.C (polar Q P w) * Polynomial.X) *
        (Polynomial.C (x i) + Polynomial.C (w i) * Polynomial.X) with hgp
  have hgpdeg : ∀ i, (gp i).natDegree ≤ 2 := by
    intro i
    simp only [hgp]
    compute_degree
  have hgpeval : ∀ z, (fun i => (gp i).eval z) = Φv z := by
    intro z
    ext i
    simp only [hgp, hΦv, hpd, hQd, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Pi.sub_apply, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul]
    ring
  set Φ := aeval gp F with hΦ
  have hΦdeg : Φ.natDegree ≤ 6 := natDegree_aeval_le hF gp hgpdeg
  have hΦeval : ∀ z, Φ.eval z = eval (Φv z) F := by
    intro z; rw [hΦ, eval_aeval, hgpeval]
  -- the seven roots
  set z : Fin 7 → k := fun j =>
    if j = 0 then -(polar Q P x) / polar Q P w
    else ((P ⨯₃ x) ⬝ᵥ r j) / ((P ⨯₃ r j) ⬝ᵥ w) with hz
  have hz0 : polar Q P (x + z 0 • w) = 0 := by
    rw [hpd]; simp only [hz, ite_true]; field_simp; ring
  have hzj : ∀ j, j ≠ 0 → x + z j • w =
      (D / ((P ⨯₃ r j) ⬝ᵥ w)) • r j + (-(((x ⨯₃ w) ⬝ᵥ r j) / ((P ⨯₃ r j) ⬝ᵥ w))) • P := by
    intro j hj
    have hdec := decomp3 P x w (r j)
    rw [← hD] at hdec
    have ha := hα j hj
    simp only [hz, hj, ite_false]
    ext i
    have := congrFun hdec i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    field_simp
    linear_combination -this
  have hΦj : ∀ j, j ≠ 0 → Φv (z j) =
      (-((D / ((P ⨯₃ r j) ⬝ᵥ w)) ^ 2 * polar Q P (r j))) • r j := by
    intro j hj
    simp only [hΦv]
    rw [hzj j hj]
    exact phi_span hQ hP (hrQ j) _ _
  have hcj : ∀ j, j ≠ 0 → -((D / ((P ⨯₃ r j) ⬝ᵥ w)) ^ 2 * polar Q P (r j)) ≠ 0 := by
    intro j hj
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (div_ne_zero hw2 (hα j hj)))
      (polar_ne_zero hQ hirr (hPj j hj) hP (hrQ j)))
  have hpj : ∀ j, j ≠ 0 → polar Q P (x + z j • w) ≠ 0 := by
    intro j hj
    rw [hzj j hj, polar_add_right hQ, polar_smul_right hQ, polar_smul_right hQ, polar_self hQ,
      hP, mul_zero, mul_zero, add_zero]
    exact mul_ne_zero (div_ne_zero hw2 (hα j hj)) (polar_ne_zero hQ hirr (hPj j hj) hP (hrQ j))
  have hroot : ∀ j, Φ.eval (z j) = 0 := by
    intro j
    rw [hΦeval]
    by_cases hj : j = 0
    · subst hj
      have : Φv (z 0) = eval (x + z 0 • w) Q • P := by
        simp only [hΦv, hz0, zero_smul, sub_zero]
      rw [this]
      exact eval_zero_of_smul hF (hrF 0) _
    · rw [hΦj j hj]
      exact eval_zero_of_smul hF (hrF j) _
  have hinj : Function.Injective z := by
    intro i j hij
    by_contra hne
    by_cases hi : i = 0
    · subst hi
      exact hpj j (Ne.symm hne) (hij ▸ hz0)
    by_cases hj : j = 0
    · subst hj
      exact hpj i hi (hij ▸ hz0)
    have h1 : Φv (z i) = Φv (z j) := by rw [hij]
    rw [hΦj i hi, hΦj j hj] at h1
    have := (hr i j hne _ (-(-((D / ((P ⨯₃ r j) ⬝ᵥ w)) ^ 2 * polar Q P (r j))))
      (by rw [h1, ← add_smul, add_neg_cancel, zero_smul])).1
    exact hcj i hi this
  have hΦ0 : Φ = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Φ hinj hroot
      (by simp only [Fintype.card_fin]; omega)
  have := hΦeval 0
  rw [hΦ0, Polynomial.eval_zero] at this
  have h2 : Φv 0 = (-(polar Q P x)) • x := by
    simp only [hΦv, zero_smul, add_zero, hx, neg_smul, zero_sub]
  rw [h2, hF.eval_smul] at this
  have h3 : (-(polar Q P x)) ^ 3 ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hpx)
  exact (mul_eq_zero.mp this.symm).resolve_left h3

/-- An irreducible conic through two distinct points has a point distinct from finitely many
given points. -/
theorem conic_exists_pt [IsAlgClosed k] {Q : MvPolynomial (Fin 3) k} (hQ : Q.IsHomogeneous 2)
    (hirr : Irreducible Q) {P r : Fin 3 → k} (hPr : Ind P r) (hP : eval P Q = 0)
    (hr : eval r Q = 0) {m : ℕ} (s : Fin m → Fin 3 → k) (hs : ∀ j, s j ≠ 0) :
    ∃ x, eval x Q = 0 ∧ ∀ j, Ind x (s j) := by
  classical
  set ℓ : Fin 3 → k := fun i => polar Q P (Pi.single i 1) with hℓ
  have hP0 := hPr.ne_zero_left
  have hℓ0 : ℓ ≠ 0 := by
    intro h
    apply polar_ne_zero hQ hirr hPr hP hr
    rw [polar_eq_dot hQ, ← hℓ, h, zero_dotProduct]
  set g : Fin m → MvPolynomial (Fin 3) k :=
    fun j => if Ind P (s j) then lin (P ⨯₃ s j) else 1 with hg
  have hf : lin ℓ * ∏ j, g j ≠ 0 := by
    refine mul_ne_zero (lin_ne_zero hℓ0) (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    simp only [hg]
    split_ifs with h
    · exact lin_ne_zero (cross_ne_zero h)
    · exact one_ne_zero
  obtain ⟨d, hd⟩ := exists_eval_ne_zero hf
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hd
  obtain ⟨hd1, hd2⟩ := hd
  have hpd : polar Q P d ≠ 0 := by rwa [polar_eq_dot hQ, ← hℓ, ← eval_lin]
  have hjd : ∀ j, Ind P (s j) → (P ⨯₃ s j) ⬝ᵥ d ≠ 0 := by
    intro j hj
    have := hd2 j (Finset.mem_univ _)
    simp only [hg, hj, ite_true, eval_lin] at this
    exact this
  have hPd := ind_of_polar hQ hP0 hP hpd
  refine ⟨eval d Q • P - polar Q P d • d, ?_, fun j => ?_⟩
  · rw [sub_eq_add_neg, ← neg_smul, conic_expand hQ, hP]; ring
  intro a b h
  by_cases hj : Ind P (s j)
  · have h1 := congrArg (fun v => (P ⨯₃ s j) ⬝ᵥ v) h
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, cross_dot_left, cross_dot_right,
      smul_eq_mul, dotProduct_zero] at h1
    have ha : a = 0 := by
      have : a * polar Q P d * ((P ⨯₃ s j) ⬝ᵥ d) = 0 := by linear_combination -h1
      simpa [hpd, hjd j hj] using this
    subst ha
    simp only [zero_smul, zero_add, smul_eq_zero] at h
    exact ⟨rfl, h.resolve_right (hs j)⟩
  · rw [ind_iff hP0] at hj
    push Not at hj
    obtain ⟨c, hc⟩ := hj
    have h1 : (a * eval d Q + b * c) • P + (-(a * polar Q P d)) • d = 0 := by
      rw [← h, hc]; module
    have ha : a = 0 := by
      have := (hPd _ _ h1).2
      simpa [hpd] using this
    subst ha
    simp only [zero_smul, zero_add, smul_eq_zero] at h
    exact ⟨rfl, h.resolve_right (hs j)⟩

end TuriMath.CayleyBacharachTheorem.CB
