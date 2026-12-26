module

public import SwLean.R151.Elementary

@[expose] public section

namespace Kaplansky.R151

section Energy

variable {R ι : Type} [CStarAlgebra R] [Fintype ι]

theorem generator_star (v : ι → R) (L y : R) :
    generator v L (star y) = star (generator v L y) := by
  simp only [generator, jump, star_add, star_mul, star_star, star_sum, mul_assoc]
  rw [add_comm (star L * star y)]

theorem energy (v : ι → R) (L y : R) (ρ : R →+ ℝ)
    (h : L + star L = -(∑ i, star (v i) * v i))
    (stat : ∀ x, ρ (generator v L x) = 0)
    (bd : ∀ x, ρ x ≤ ‖x‖) (hy : ‖y‖ ≤ 1) :
    (∑ i, ρ (star (v i * y - y * v i) * (v i * y - y * v i))) ≤
      2 * ‖generator v L y‖ := by
  rw [← map_sum, ← square_sum v L y h, map_sub, map_sub, stat]
  let a := generator v L (star y) * y
  let b := star y * generator v L y
  have ha : -ρ a ≤ ‖generator v L y‖ := by
    rw [← map_neg]
    apply (bd _).trans
    unfold a
    rw [norm_neg, generator_star]
    apply (norm_mul_le _ _).trans
    rw [norm_star]
    exact mul_le_of_le_one_right (norm_nonneg _) hy
  have hb : -ρ b ≤ ‖generator v L y‖ := by
    rw [← map_neg]
    apply (bd _).trans
    unfold b
    rw [norm_neg]
    apply (norm_mul_le _ _).trans
    rw [norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) hy
  change 0 - ρ a - ρ b ≤ _
  linarith

end Energy

theorem cesaro {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →ₗ[ℝ] E) (D : E → E) (x : ℕ → E)
    (step : ∀ j, T (x j) = x (j+1)) (bd : ∀ j, ‖x j‖ ≤ 1)
    (t C : ℝ) (ht : 0 < t)
    (err : ∀ z, ‖z‖ ≤ 1 → ‖T z - z - t • D z‖ ≤ C*t^2)
    (n : ℕ) (hn : 0 < n) :
    let y := (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, x j
    ‖y‖ ≤ 1 ∧ ‖D y‖ ≤ 2 / ((n : ℝ)*t) + C*t := by
  intro y
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hy : ‖y‖ ≤ 1 := by
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hn').le]
    apply (inv_mul_le_iff₀ hn').mpr
    apply (norm_sum_le _ _).trans
    have hb : (∑ j ∈ Finset.range n, ‖x j‖) ≤
        ∑ _j ∈ Finset.range n, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ => bd j
    simpa using hb
  refine ⟨hy,?_⟩
  have tel : T y - y = (n : ℝ)⁻¹ • (x n - x 0) := by
    dsimp only [y]
    rw [map_smul, ← smul_sub, map_sum, ← Finset.sum_sub_distrib]
    simp only [step, Finset.sum_range_sub]
  have small : ‖T y - y‖ ≤ 2 / (n : ℝ) := by
    rw [tel, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hn').le,
      div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_sub_le _ _).trans (by linarith [bd n, bd 0])
  have h := norm_sub_le (T y - y) (T y - y - t • D y)
  rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht.le] at h
  calc
    _ ≤ (2 / (n : ℝ) + C*t^2) / t := by
      rw [le_div_iff₀ ht, mul_comm]
      exact h.trans (add_le_add small (err y hy))
    _ = _ := by field_simp

end Kaplansky.R151