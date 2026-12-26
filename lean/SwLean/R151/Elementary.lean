module

public import Mathlib

@[expose] public section

open Set

namespace Kaplansky.R151

noncomputable def multiplier (s : ℝ) :=
  Real.exp (s/2) / (1 + Real.exp (s/2))

/-- Both reflected-frequency identities of 151.3. -/
theorem reflected (s : ℝ) :
    multiplier s + multiplier (-s) = 1 ∧
    multiplier s + Real.exp s * multiplier (-s) = Real.exp (s/2) := by
  have he : Real.exp s = Real.exp (s/2) * Real.exp (s/2) := by
    rw [← Real.exp_add, show s/2 + s/2 = s by ring]
  have hp := Real.exp_pos (s/2)
  have hn : multiplier (-s) = 1 / (1 + Real.exp (s/2)) := by
    unfold multiplier
    rw [show -s/2 = -(s/2) by ring, Real.exp_neg]
    field_simp
    ring
  rw [hn,he]
  unfold multiplier
  constructor <;> (field_simp; try ring)

section Algebra

variable {R ι : Type} [Ring R] [StarRing R] [Fintype ι]

def jump (v : ι → R) (x : R) :=
  ∑ i, star (v i) * x * v i

def generator (v : ι → R) (L x : R) :=
  star L * x + x * L + jump v x

/-- The generator product identity, before applying the state. -/
theorem square_sum (v : ι → R) (L y : R)
    (h : L + star L = -(∑ i, star (v i) * v i)) :
    generator v L (star y * y) - generator v L (star y) * y -
      star y * generator v L y =
    ∑ i, star (v i * y - y * v i) * (v i * y - y * v i) := by
  calc
    _ = jump v (star y * y) - jump v (star y) * y -
        star y * jump v y - star y * (L + star L) * y := by
      unfold generator
      noncomm_ring
    _ = _ := by
      rw [h]
      simp only [jump, mul_neg, neg_mul, sub_neg_eq_add,
        Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [star_sub, star_mul]
      noncomm_ring

/-- Adding a binary measurement in front of a normalized family
preserves the total effect. -/
theorem prepend_test (v : ι → R) (a n : R)
    (hv : ∑ i, star (v i) * v i = 1)
    (ha : star a * a + star n * n = 1) :
    star a * a + (∑ i, star (v i * n) * (v i * n)) = 1 := by
  calc
    _ = star a * a + star n * (∑ i, star (v i) * v i) * n := by
      simp only [star_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = 1 := by rw [hv,mul_one,ha]

/-- Finite row reconstruction with the two support factors retained. -/
theorem finite_row (v : ι → R) (x : R) :
    (∑ i, ∑ j, v i * (star (v i) * x * v j) * star (v j)) =
    (∑ i, v i * star (v i)) * x * (∑ j, v j * star (v j)) := by
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  simp only [mul_assoc]

theorem finite_recover (v : ι → R) (x : R)
    (h : ∑ i, v i * star (v i) = 1) :
    (∑ i, ∑ j, v i * (star (v i) * x * v j) * star (v j)) = x := by
  rw [finite_row, h, one_mul, mul_one]

end Algebra

section Returns

variable {S : Type} [Semigroup S] [TopologicalSpace S] [T2Space S]

/-- Ellis-Numakura on a compact multiplicatively closed subset.
Only multiplication on the right by a fixed element is continuous. -/
theorem compact_idem (cont : ∀ r : S, Continuous fun x => x * r)
    (T : Set S) (ne : T.Nonempty) (hc : IsCompact T)
    (hm : ∀ ⦃a b⦄, a ∈ T → b ∈ T → a * b ∈ T) :
    ∃ p ∈ T, p * p = p := by
  let _ : Semigroup T := {
    mul := fun a b => ⟨a.val * b.val, hm a.property b.property⟩
    mul_assoc := fun a b c => Subtype.ext (mul_assoc a.val b.val c.val) }
  obtain ⟨a,ha⟩ := ne
  let _ : Nonempty T := ⟨⟨a,ha⟩⟩
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp hc
  have h (r : T) : Continuous fun x : T => x * r := by
    have hv : Continuous (fun x : T => x.val * r.val) :=
      (cont r.val).comp continuous_subtype_val
    exact hv.subtype_mk (fun x => hm x.property r.property)
  obtain ⟨p,hp⟩ :=
    exists_idempotent_of_compact_t2_of_continuous_mul_left h
  exact ⟨p.val,p.property,congrArg (fun x : T => x.val) hp⟩

/-- The two-semigroup common-return argument of 151.4.
Continuity of the action of a limiting transformation is unnecessary. -/
theorem common_returns (cont : ∀ r : S, Continuous fun x => x * r)
    (I Z : Set S) (ni : I.Nonempty) (nz : Z.Nonempty)
    (ci : IsCompact I) (cz : IsCompact Z)
    (ii : ∀ ⦃a b⦄, a ∈ I → b ∈ I → a * b ∈ I)
    (zz : ∀ ⦃a b⦄, a ∈ Z → b ∈ Z → a * b ∈ Z)
    (iz : ∀ ⦃a b⦄, a ∈ I → b ∈ Z → a * b ∈ I)
    (zi : ∀ ⦃a b⦄, a ∈ Z → b ∈ I → a * b ∈ I)
    {K : Type} (act : S → K → K)
    (comp : ∀ a b x, act (a * b) x = act a (act b x))
    (x : K) :
    ∃ y, (∃ q ∈ Z, act q y = y) ∧ (∃ r ∈ I, act r y = y) := by
  obtain ⟨q,hq,qq⟩ := compact_idem cont Z nz cz zz
  let J := I ∩ {a | a * q = a}
  have cj : IsCompact J :=
    ci.inter_right (isClosed_eq (cont q) continuous_id)
  have nj : J.Nonempty := by
    obtain ⟨a,ha⟩ := ni
    exact ⟨a*q,iz ha hq,(mul_assoc a q q).trans (by rw [qq])⟩
  have jj : ∀ ⦃a b⦄, a ∈ J → b ∈ J → a * b ∈ J := by
    intro a b ha hb
    have e : b * q = b := hb.2
    exact ⟨ii ha.1 hb.1,(mul_assoc a b q).trans (by rw [e])⟩
  obtain ⟨p,hp,pp⟩ := compact_idem cont J nj cj jj
  have pq : p * q = p := hp.2
  have idm : q * p * (q * p) = q * p := by
    rw [← mul_assoc, mul_assoc q p q, pq, mul_assoc, pp]
  refine ⟨act (q*p) x, ⟨q,hq,?_⟩, ⟨q*p,zi hq hp.1,?_⟩⟩
  · rw [← comp, ← mul_assoc, qq]
  · rw [← comp,idm]

end Returns

/-- The corrected approximation in 151.5.
Here u is the vector u h and a is the fixed left approximant. -/
theorem move_vector {H : Type} [MetricSpace H]
    (t a : H → H) (η h u : H) (C : ℝ)
    (ht : Isometry t) (comm : t (a h) = a (t h))
    (bound : ∀ x y, dist (a x) (a y) ≤ C * dist x y) :
    dist (t η) (a u) ≤ dist η (a h) + C * dist (t h) u := by
  refine (dist_triangle _ (t (a h)) _).trans ?_
  rw [ht.dist_eq,comm]
  exact add_le_add le_rfl (bound _ _)

/-- Scalar inequality used in the polar replacement. -/
theorem polar_scalar (s : ℝ) (hs : 0 ≤ s) :
    (1-s)^2 ≤ (1-s^2)^2 := by
  have h : 0 ≤ (1-s)^2 * (s * (2+s)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg hs (by linarith))
  linarith

section Moment

variable {I : Type} [Fintype I] [DecidableEq I]

def hits (i k a : I) : ℕ :=
  (if i = a then 1 else 0) + (if k = a then 1 else 0)

omit [Fintype I] in
/-- Rotating the phase at any one label forces equal multiplicities
of that label on the two sides of a nonzero term. -/
theorem phase_balance {i j k l : I} {z : ℂ} (hz : z ≠ 0)
    (rot : ∀ a, Complex.I ^ hits i k a * z = Complex.I ^ hits j l a * z)
    (a : I) : hits i k a = hits j l a := by
  have eq := congrArg Complex.re (mul_right_cancel₀ hz (rot a))
  have bound (x y : I) : hits x y a ≤ 2 := by
    unfold hits
    split_ifs <;> decide
  have h₁ := bound i k
  have h₂ := bound j l
  generalize hits i k a = u at h₁ eq ⊢
  generalize hits j l a = v at h₂ eq ⊢
  interval_cases u <;> interval_cases v
  all_goals first | rfl | norm_num [pow_two, Complex.I_mul_I] at eq

omit [Fintype I] in
/-- Exhaustive, disjoint classification of the surviving terms.
The all-equal case belongs to the first alternative. -/
theorem pairing {i j k l : I} (h : ∀ a, hits i k a = hits j l a) :
    (j = i ∧ l = k) ∨ (j ≠ i ∧ l = i ∧ k = j) := by
  by_cases e : j = i
  · refine Or.inl ⟨e,?_⟩
    by_contra f
    have a := h k
    simp [hits,e,f] at a
  · have f : l = i := by
      by_contra g
      have a := h i
      simp [hits,e,g] at a
    refine Or.inr ⟨e,f,?_⟩
    by_contra g
    have a := h k
    simp [hits,f,Ne.symm g] at a

/-- Scalar-tested fourth-moment estimate.
t = 1/L, r = d(a), z = d/(epsilon L).
B is the expected real part of each ordered four-index term.
No symmetry or commutativity of the entries of B is used. -/
theorem fourth (B : I → I → I → I → ℝ) (t r z : ℝ)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (mass : (Fintype.card I : ℝ) * t = 1)
    (phase : ∀ i j k l, B i j k l ≠ 0 → ∀ a, hits i k a = hits j l a)
    (diag : ∀ i k, k ≠ i → B i i k k ≤ t^2)
    (cross : ∀ i j, j ≠ i → B i j j i ≤ r * t^2)
    (same : ∀ i, B i i i i ≤ z * t) :
    (∑ i, ∑ j, ∑ k, ∑ l, B i j k l) - 1 ≤ r + z := by
  let U (i j k l : I) :=
    (if l = k then (if j = i then t^2 else 0) else 0) +
    (if l = i then (if k = j then r*t^2 else 0) else 0) +
    (if l = i then
      (if k = i then (if j = i then z*t else 0) else 0) else 0)
  have major (i j k l : I) : B i j k l ≤ U i j k l := by
    by_cases h : B i j k l = 0
    · rw [h]
      unfold U
      split_ifs <;> positivity
    rcases pairing (phase i j k l h) with ⟨e,f⟩ | ⟨e,f,g⟩
    · subst j
      subst l
      by_cases a : k = i
      · subst k
        simp only [U]
        exact (same i).trans (le_add_of_nonneg_left (by positivity))
      · simpa [U,a] using diag i k a
    · subst l
      subst k
      simpa [U,e,Ne.symm e] using cross i j e
  have bound : (∑ i, ∑ j, ∑ k, ∑ l, B i j k l) ≤ 1 + r + z := by
    calc
      _ ≤ ∑ i, ∑ j, ∑ k, ∑ l, U i j k l := by
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
            major i j k l
      _ = ((Fintype.card I : ℝ) * t)^2 +
          r * ((Fintype.card I : ℝ) * t)^2 +
          z * ((Fintype.card I : ℝ) * t) := by
        simp only [U, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_ite, mul_zero]
        ring
      _ = _ := by rw [mass]; ring
  linarith

end Moment

end Kaplansky.R151