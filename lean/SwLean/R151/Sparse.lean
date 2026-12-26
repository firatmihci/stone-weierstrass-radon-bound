module
public import SwLean.R151.Elementary
/-! # Sparse fourth moment -/
@[expose] public section

namespace Kaplansky.R151

theorem sparse {I Ω R : Type} [Fintype I] [DecidableEq I] [CStarAlgebra R]
    (A : I → Ω → R) (E : (Ω → ℂ) →ₗ[ℂ] ℂ) (φ : R →ₗ[ℂ] ℂ)
    (t r z : ℝ) (ht : 0 ≤ t) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (mass : (Fintype.card I : ℝ)*t = 1) (unit : φ 1 = 1)
    (mono : ∀ f g : Ω → ℂ, (∀ w, (f w).re ≤ (g w).re) → (E f).re ≤ (E g).re)
    (pair : ∀ i j, j ≠ i → ∀ F : R → R → ℂ,
      E (fun w => F (A i w) (A j w)) = E (fun w => E (fun v => F (A i w) (A j v))))
    (rot : ∀ a : I, ∀ F : (I → R) → (I → R) → ℂ,
      let p := fun i => Complex.I ^ (if i = a then 1 else 0 : ℕ)
      E (fun w => F (fun i => p i • star (A i w)) (fun i => A i w)) =
      E (fun w => F (fun i => star (A i w)) (fun i => p i • A i w)))
    (col : ∀ i x, E (fun w => φ (x * (star (A i w) * A i w))) = (t : ℂ) * φ x)
    (row : ∀ i x, (E (fun w => φ (star x * A i w * (star (A i w) * x)))).re ≤
      r*t * (φ (star x * x)).re)
    (bd : ∀ i w x, (φ (star x * A i w * (star (A i w) * x))).re ≤
      z * (φ (star x * x)).re) :
    let B := fun i j k l => E fun w => φ (star (A i w) * A j w * (star (A k w) * A l w))
    (∑ i, ∑ j, ∑ k, ∑ l, (B i j k l).re) - 1 ≤ r + z := by
  intro B
  have sc (c : ℂ) (f : Ω → ℂ) : E (fun w => c • f w) = c * E f :=
    map_smul E c f
  have le (i : I) (c : ℝ) (f : Ω → ℂ)
      (h : ∀ w, (f w).re ≤ c * (φ (star (A i w) * A i w)).re) :
      (E f).re ≤ c*t := by
    have m := col i 1
    simp only [one_mul,unit,mul_one] at m
    have g := mono f (fun w => (c : ℂ) • φ (star (A i w) * A i w))
      (by simpa [smul_eq_mul,Complex.mul_re] using h)
    rw [sc,m] at g
    simpa [Complex.mul_re] using g
  refine fourth (fun i j k l => (B i j k l).re) t r z ht hr hz mass ?_ ?_ ?_ ?_
  · intro i j k l h
    refine phase_balance (z := B i j k l) (fun e => h (by simp [e])) ?_
    intro a
    simpa only [B,hits,pow_add,smul_mul_assoc,mul_smul_comm,map_smul,sc,
      mul_assoc,mul_comm,mul_left_comm] using
      rot a (fun x y => φ (x i * y j * (x k * y l)))
  · intro i k h
    unfold B
    rw [pair i k h (fun x y => φ (star x * x * (star y * y))),sq]
    apply le i t
    intro w
    simp [col,Complex.mul_re]
  · intro i j h
    unfold B
    rw [pair i j h (fun x y => φ (star x * y * (star y * x))),sq,← mul_assoc r]
    exact le i (r*t) _ (fun w => row j (A i w))
  · intro i
    exact le i z _ (fun w => bd i w (A i w))

end Kaplansky.R151
