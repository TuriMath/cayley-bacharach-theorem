import Mathlib

/-!
# Cayley–Bacharach theorem (statement A)

Source (Wikipedia, "Cayley–Bacharach theorem", original form):
> Assume that two cubics C₁ and C₂ in the projective plane meet in nine (different) points, as they
> do in general over an algebraically closed field. Then every cubic that passes through any eight
> of the points also passes through the ninth point.
-/

namespace TuriMath.CayleyBacharachTheorem.A

open MvPolynomial
open scoped LinearAlgebra.Projectivization

/-- A cubic in the projective plane over `k`: a nonzero homogeneous polynomial of degree 3 in the
three homogeneous coordinates `X 0, X 1, X 2`. Reducible cubics (e.g. three lines) are allowed. -/
def IsCubic {k : Type*} [Field k] (F : MvPolynomial (Fin 3) k) : Prop :=
  F.IsHomogeneous 3 ∧ F ≠ 0

/-- The curve `F = 0` passes through the point `p` of `ℙ²(k)`: `F` vanishes at a representative
of `p`. For homogeneous `F` the choice of representative does not matter
(see `passesThrough_mk` in the sanity section). -/
def PassesThrough {k : Type*} [Field k] (F : MvPolynomial (Fin 3) k)
    (p : ℙ k (Fin 3 → k)) : Prop :=
  eval p.rep F = 0

/-- **Cayley–Bacharach theorem** (original form).

Mapping from the source to the Lean:
* "over an algebraically closed field" → `∀ (k : Type) [Field k] [IsAlgClosed k]`, any
  characteristic (`Type`, universe 0, for a universe-free `Prop`).
* "in the projective plane" → points are `ℙ k (Fin 3 → k)` (Mathlib's `Projectivization` of `k³`).
* "two cubics C₁ and C₂" → `C₁ C₂ : MvPolynomial (Fin 3) k` with `IsCubic C₁`, `IsCubic C₂`
  (nonzero, homogeneous of degree 3; no irreducibility or "no common component" assumed).
* "meet in nine (different) points" → there is a finset `S` of points with `S.card = 9` such that
  a point lies in `S` iff both `C₁` and `C₂` pass through it; i.e. the common zero set is exactly
  nine distinct points.
* "every cubic" → `∀ C, IsCubic C`.
* "that passes through any eight of the points" → for any `q ∈ S` (the left-out ninth point),
  `C` passes through every `p ∈ S` with `p ≠ q`.
* "also passes through the ninth point" → `PassesThrough C q`.
-/
def Statement : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (C₁ C₂ : MvPolynomial (Fin 3) k),
    IsCubic C₁ → IsCubic C₂ →
    ∀ S : Finset (ℙ k (Fin 3 → k)),
      S.card = 9 →
      (∀ p, p ∈ S ↔ PassesThrough C₁ p ∧ PassesThrough C₂ p) →
      ∀ C : MvPolynomial (Fin 3) k, IsCubic C →
        ∀ q ∈ S, (∀ p ∈ S, p ≠ q → PassesThrough C p) → PassesThrough C q

/-! ## Sanity section -/

/-- `PassesThrough` does not depend on the representative, for homogeneous polynomials. -/
theorem passesThrough_mk {k : Type*} [Field k] {F : MvPolynomial (Fin 3) k} {n : ℕ}
    (hF : F.IsHomogeneous n) (v : Fin 3 → k) (hv : v ≠ 0) :
    PassesThrough F (Projectivization.mk k v hv) ↔ eval v F = 0 := by
  unfold PassesThrough
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff k _ v
    (Projectivization.rep_ne_zero _) hv).1 (Projectivization.mk_rep _)
  rw [← ha, Units.smul_def, hF.eval_smul]
  simp [Units.ne_zero]

/-- `X i (X i - X 2) (X i - 2 X 2)`: three concurrent lines. -/
noncomputable def lines3 (i : Fin 3) : MvPolynomial (Fin 3) ℂ :=
  X i * (X i - X 2) * (X i - C 2 * X 2)

theorem lines3_hom (i : Fin 3) : (lines3 i).IsHomogeneous 3 := by
  have h1 : ∀ j : Fin 3, (X j : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := fun j => isHomogeneous_X _ _
  have hc : (C 2 * X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
    simpa using (isHomogeneous_C (Fin 3) (2 : ℂ)).mul (h1 2)
  exact ((h1 i).mul ((h1 i).sub (h1 2))).mul ((h1 i).sub hc)

theorem eval_lines3 (i : Fin 3) (w : Fin 3 → ℂ) :
    eval w (lines3 i) = w i * (w i - w 2) * (w i - 2 * w 2) := by
  simp [lines3]

theorem lines3_ne_zero (i : Fin 3) (hi : i ≠ 2) : lines3 i ≠ 0 := by
  intro h
  have := congrArg (eval ![(3 : ℂ), 3, 1]) h
  rw [eval_lines3] at this
  fin_cases i
  · norm_num at this
  · norm_num at this
  · exact absurd rfl hi

noncomputable def vec (ab : Fin 3 × Fin 3) : Fin 3 → ℂ := ![(ab.1 : ℕ), (ab.2 : ℕ), 1]

theorem vec_ne_zero (ab : Fin 3 × Fin 3) : vec ab ≠ 0 := by
  intro h; have := congrFun h 2; simp [vec] at this

noncomputable def pt (ab : Fin 3 × Fin 3) : ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ (vec ab) (vec_ne_zero ab)

theorem pt_injective : Function.Injective pt := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h
  have h2 := congrFun hc 2
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp [vec] at h2 h0 h1
  subst h2
  simp only [one_mul, Nat.cast_inj] at h0 h1
  ext <;> simp_all [Fin.val_inj]

open scoped Classical in
noncomputable def S : Finset (ℙ ℂ (Fin 3 → ℂ)) := Finset.univ.image pt

theorem S_card : S.card = 9 := by
  classical
  rw [S, Finset.card_image_of_injective _ pt_injective]; rfl

/-- If `w i * (w i - w 2) * (w i - 2 w 2) = 0` and `w 2 ≠ 0` then `w i = a * w 2` with
`a ∈ {0,1,2}`. -/
theorem root_cases (x z : ℂ) (h : x * (x - z) * (x - 2 * z) = 0) :
    ∃ a : Fin 3, x = (a : ℕ) * z := by
  rcases mul_eq_zero.1 h with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp; linear_combination h⟩
  · exact ⟨2, by simp; linear_combination h⟩

theorem mem_S_iff (p : ℙ ℂ (Fin 3 → ℂ)) :
    p ∈ S ↔ PassesThrough (lines3 0) p ∧ PassesThrough (lines3 1) p := by
  constructor
  · intro hp
    classical
    obtain ⟨a, b, rfl⟩ : ∃ a b, pt (a, b) = p := by simpa [S] using hp
    rw [pt, passesThrough_mk (lines3_hom 0), passesThrough_mk (lines3_hom 1),
      eval_lines3, eval_lines3]
    fin_cases a <;> fin_cases b <;> norm_num [vec]
  · rintro ⟨h0, h1⟩
    rw [← Projectivization.mk_rep p] at h0 h1 ⊢
    have hw : p.rep ≠ 0 := p.rep_ne_zero
    rw [passesThrough_mk (lines3_hom 0), eval_lines3] at h0
    rw [passesThrough_mk (lines3_hom 1), eval_lines3] at h1
    obtain ⟨a, ha⟩ := root_cases _ _ h0
    obtain ⟨b, hb⟩ := root_cases _ _ h1
    have hz : p.rep 2 ≠ 0 := by
      intro hz
      apply hw
      ext i; fin_cases i
      · simpa [hz] using ha
      · simpa [hz] using hb
      · simpa using hz
    classical
    simp only [S]
    refine Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, ?_⟩
    rw [pt, Projectivization.mk_eq_mk_iff' ℂ _ _ _ _]
    refine ⟨(p.rep 2)⁻¹, ?_⟩
    ext i; fin_cases i
    · simp [vec, ha]; field_simp
    · simp [vec, hb]; field_simp
    · simp [vec, hz]

/-- **Sanity: the hypotheses can all hold at once.** Over `ℂ` (algebraically closed), the cubics
`C₁ = X₀(X₀ - X₂)(X₀ - 2X₂)` and `C₂ = X₁(X₁ - X₂)(X₁ - 2X₂)` (each three concurrent lines) meet
in exactly the nine distinct points `(a : b : 1)`, `a, b ∈ {0, 1, 2}`. -/
example : ∃ (C₁ C₂ : MvPolynomial (Fin 3) ℂ) (S : Finset (ℙ ℂ (Fin 3 → ℂ))),
    IsCubic C₁ ∧ IsCubic C₂ ∧ S.card = 9 ∧
    (∀ p, p ∈ S ↔ PassesThrough C₁ p ∧ PassesThrough C₂ p) :=
  ⟨lines3 0, lines3 1, S, ⟨lines3_hom 0, lines3_ne_zero 0 (by decide)⟩, ⟨lines3_hom 1, lines3_ne_zero 1 (by decide)⟩,
    S_card, mem_S_iff⟩

/-- Sanity: the hypotheses of the conclusion can hold too (with a cubic `C` passing through eight,
indeed all nine, of the points: `C = C₁`). -/
example : IsCubic (lines3 0) ∧ ∀ q ∈ S, ∀ p ∈ S, p ≠ q → PassesThrough (lines3 0) p :=
  ⟨⟨lines3_hom 0, lines3_ne_zero 0 (by decide)⟩, fun _ _ p hp _ => ((mem_S_iff p).1 hp).1⟩

end TuriMath.CayleyBacharachTheorem.A
