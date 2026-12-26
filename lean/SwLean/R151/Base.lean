module

public import SwLean.R151.Columns
public import SwLean.R151.Returns
public import SwLean.R151.Sparse

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Cardinal ENNReal

namespace Kaplansky.R151

abbrev Card0 := Cardinal.{0}

def DenseBound (X : Type) [TopologicalSpace X] (k : Card0) :=
  ∃ s : Set X, Dense s ∧ #s ≤ k

def WeightBound (X : Type) [TopologicalSpace X] (k : Card0) :=
  ∃ U : Set (Set X), TopologicalSpace.IsTopologicalBasis U ∧ #U ≤ k

def RadonProb {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) :=
  μ univ = 1 ∧
  ∀ s : Set X, MeasurableSet s → ∀ r : ℝ≥0∞, r < μ s →
    ∃ t : Set X, t ⊆ s ∧ IsCompact t ∧ r < μ t

def RadonLower (m : Card0) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X), RadonProb μ →
    ∀ k : Card0, ℵ₀ ≤ k → WeightBound X k →
    ∀ (I : Type), #I ≤ k → ∀ F : I → Set X,
    (∀ i, IsClosed (F i)) → (∀ i, μ (F i) = 0) →
    (⋃ i, F i) = univ → m ≤ k

def MC (k : Card0) := ∃ m, RadonLower m ∧ k < m

section

variable {X : Type} [Ring X] [Star X] [SMul ℂ X] [TopologicalSpace X]

def Pos (f : X → ℂ) :=
  Continuous f ∧ (∀ x y, f (x + y) = f x + f y) ∧
  (∀ (z : ℂ) x, f (z • x) = z * f x) ∧
  ∀ x, ∃ r : ℝ, 0 ≤ r ∧ f (star x * x) = (r : ℂ)

def states (X : Type) [Ring X] [Star X] [SMul ℂ X]
    [TopologicalSpace X] : Set (X → ℂ) :=
  {f | Pos f ∧ f 1 = 1}

def Separates (B : Set X) :=
  ∀ ⦃f g⦄, f ∈ extremePoints ℝ (states X) →
    g ∈ extremePoints ℝ (states X) → EqOn f g B → f = g

end

structure Inc where
  A : Type
  [alg : CStarAlgebra A]
  B : StarSubalgebra ℂ A
  C : StarSubalgebra ℂ A
  le : B ≤ C
  cb : IsClosed (B : Set A)
  cc : IsClosed (C : Set A)

attribute [instance] Inc.alg

def nested {A : Type} [ca : CStarAlgebra A] {B C : StarSubalgebra ℂ A}
    (h : B ≤ C) (cb : IsClosed (B : Set A)) (cc : IsClosed (C : Set A)) :
    Inc :=
  { A := A, alg := ca, B := B, C := C, le := h, cb := cb, cc := cc }

def Inc.j (i : Inc) (b : i.B) : i.C :=
  ⟨b.val, i.le b.property⟩

def Pair (i : Inc) (k : Card0) :=
  ℵ₀ ≤ k ∧ DenseBound i.B k ∧ DenseBound i.C k ∧ Separates (range i.j)

-- 1.1, Lemma red.
def Red : Prop :=
  ∀ (A : Type) [CStarAlgebra A] (B : StarSubalgebra ℂ A)
    (cb : IsClosed (B : Set A)), Separates (B : Set A) →
    ∀ k : Card0, ℵ₀ ≤ k → DenseBound B k → ∀ x : A, star x = x →
    ∃ C : StarSubalgebra ℂ A, ∃ h : B ≤ C, ∃ cc : IsClosed (C : Set A),
      x ∈ C ∧ Pair (nested h cb cc) k

-- 1.6, Lemma excl.
def Purity : Prop :=
  ∀ (i : Inc) k, Pair i k → MC k →
    ∀ α ∈ states i.C, ∀ χ ∈ states i.B,
    (∀ l : i.C → ℂ, Pos l → Pos (α - l) →
      ∀ b, l (i.j b) = l 1 * χ b) →
    χ ∈ extremePoints ℝ (states i.B)

abbrev K (i : Inc) := ↥(states i.C)

def bad (i : Inc) (χ : i.B → ℂ) (b : i.B) (n : ℕ) : Set (K i) :=
  {a | ∃ l : i.C → ℂ, Pos l ∧ Pos (a.val - l) ∧
    1 / ((n : ℝ) + 1) ≤ ‖l (i.j b) - l 1 * χ b‖}

def Marginal (i : Inc) (k : Card0) (χ : i.B → ℂ) : Prop :=
  letI : MeasurableSpace (K i) := borel (K i)
  CompactSpace (K i) ∧ WeightBound (K i) k ∧
  ∃ μ : Measure (K i), RadonProb μ ∧
    ∀ b n, IsClosed (bad i χ b n) ∧ μ (bad i χ b n) = 0

theorem noMarginal (pur : Purity) (i : Inc) (k : Card0)
    (hp : Pair i k) (mc : MC k) (χ : i.B → ℂ) (hχ : χ ∈ states i.B)
    (hn : χ ∉ extremePoints ℝ (states i.B)) : ¬ Marginal i k χ := by
  letI : MeasurableSpace (K i) := borel (K i)
  letI : BorelSpace (K i) := ⟨rfl⟩
  intro h
  obtain ⟨hc, hw, μ, hr, hb⟩ := h
  letI : CompactSpace (K i) := hc
  obtain ⟨s, hs, hi⟩ := hp.2.1
  obtain ⟨m, hm, lt⟩ := mc
  have size : #(s × ℕ) ≤ k := by
    rw [Cardinal.mk_prod, Cardinal.mk_nat]
    have hk := hp.1
    have h : #s * ℵ₀ ≤ k * k := by gcongr
    simpa using h.trans_eq (Cardinal.mul_eq_self hk)
  let F := fun p : s × ℕ => bad i χ p.1.val p.2
  apply not_le_of_gt lt
  apply hm (K i) μ hr k hp.1 hw (s × ℕ) size F
    (fun p => (hb p.1.val p.2).1) (fun p => (hb p.1.val p.2).2)
  apply eq_univ_of_forall
  intro a
  by_contra ha
  apply hn
  refine pur i k hp ⟨m, hm, lt⟩ a.val a.property χ hχ ?_
  intro l hl hd
  have sub : s ⊆ {b | l (i.j b) = l 1 * χ b} := by
    intro b hbs
    change l (i.j b) = l 1 * χ b
    by_contra ne
    obtain ⟨n, he⟩ :=
      exists_nat_one_div_lt (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
    apply ha
    refine mem_iUnion.mpr ⟨(⟨b, hbs⟩, n), ?_⟩
    exact ⟨l, hl, hd, he.le⟩
  have hj : Continuous i.j :=
    continuous_subtypeVal.subtype_mk (fun b : i.B => i.le b.property)
  have h0 : Continuous (fun _ : i.B => l 1) := continuous_const
  have cl : IsClosed {b | l (i.j b) = l 1 * χ b} :=
    isClosed_eq (hl.1.comp hj) (h0.mul hχ.1.1)
  exact fun b => closure_minimal sub cl (hs b)

structure Hilb where
  V : Type
  [ng : NormedAddCommGroup V]
  [ip : InnerProductSpace ℂ V]
  [cs : CompleteSpace V]

attribute [instance] Hilb.ng Hilb.ip Hilb.cs

abbrev Op (H : Hilb) := H.V →L[ℂ] H.V

variable {H : Hilb}

def comm (S : Set (Op H)) : Set (Op H) :=
  {x | ∀ y ∈ S, x * y = y * x}

def cut (S : Set (Op H)) (p : Op H) :=
  {x ∈ S | p * x * p = x}

def proj (S : Set (Op H)) (p : Op H) :=
  p ∈ S ∧ p ≠ 0 ∧ star p = p ∧ p * p = p

def uni (S : Set (Op H)) (p u : Op H) :=
  u ∈ S ∧ star u * u = p ∧ u * star u = p

def minimal (S : Set (Op H)) (p : Op H) :=
  proj S p ∧ ∀ x ∈ cut S p, ∃ z : ℂ, x = z • p

def typeOne (S : Set (Op H)) :=
  ∃ p, minimal S p

/-- Definition 4.2. The commutant corner carries countably many unitaries with scalar relative commutant. Ample multiplicity realizes the countably cyclic B-part of the maximal tensor representation. Match with the paper checked by hand. -/
def accessible (S : Set (Op H)) (r : Op H) :=
  minimal (S ∩ comm S) r ∧
  ∃ q, proj (cut (comm S) r) q ∧ ∃ u : ℕ → Op H,
    (∀ n, uni (comm S) q (u n)) ∧
    ∀ x ∈ cut (comm S) q ∩ comm (range u), ∃ z : ℂ, x = z • q

structure Rep (i : Inc) where
  H : Hilb
  π : i.C →⋆ₐ[ℂ] Op H
  ample : ∀ f : ℕ → i.C → ℂ, (∀ n, f n ∈ states i.C) →
    ∃ v : ℕ → H.V, ∀ j l a, inner ℂ (v j) (π a (v l)) =
      if j = l then f j a else 0

variable {i : Inc}

/-- Concrete B**. State extension and ample make the normal extension faithful. -/
def Rep.M (p : Rep i) :=
  comm (comm (range (p.π ∘ i.j)))

/-- Concrete C**. Ample realizes every state and countably many orthogonal copies. -/
def Rep.N (p : Rep i) :=
  comm (comm (range (fun x => p.π x)))

-- Matrix positivity is tested in the ambient operator algebra.
def cpOn {X : Type} [Ring X] [Star X] [SMul ℂ X]
    (S : Set X) (T : Set (Op H)) (F : X → Op H) :=
  MapsTo F S T ∧
  (∀ x ∈ S, ∀ y ∈ S, F (x+y) = F x + F y) ∧
  (∀ (z : ℂ) x, x ∈ S → F (z • x) = z • F x) ∧
  ∀ n (a : Fin n → Fin n → X), (∀ j l, a j l ∈ S) →
    ∃ b : Fin n → Fin n → Op H, ∀ j l,
      F (∑ k, star (a k j) * a k l) =
        ∑ k, star (b k j) * b k l

def ExtendsTo (p : Rep i) (r : Op p.H) :=
  ∃ F : i.C → Op p.H, cpOn univ (cut p.M r) F ∧
    F 1 = r ∧ ∀ b, F (i.j b) = r * p.π (i.j b) * r

def Retract (S T : Set (Op H)) :=
  ∃ G : Op H → Op H, cpOn S T G ∧ ∀ x ∈ T, G x = x

-- Atomic follows from Amplify by atomicOf in Inputs.
def Atomic : Prop :=
  ∀ (i : Inc) (p : Rep i) r, accessible p.M r →
    typeOne (cut p.M r) → ExtendsTo p r

-- 8.2, Lemma onecorner.
def Amplify : Prop :=
  ∀ (i : Inc) (p : Rep i) r, accessible p.M r →
    ∀ e, proj (cut p.M r) e →
    Retract (cut p.N e) (cut p.M e) → ExtendsTo p r

-- Takesaki I, universal representation, 1.3.2.
def Universal : Prop :=
  ∀ i : Inc, Nonempty (Rep i)

-- 1.4, Lemma fix.
def Fixing : Prop :=
  ∀ (i : Inc) k, Pair i k → MC k →
    (∃ p : Rep i, ExtendsTo p 1) → i.C ≤ i.B

def ω (v : H.V) (x : Op H) :=
  inner ℂ v (x v)

def ballOf (S : Set (Op H)) :=
  {x ∈ S | ‖x‖ ≤ 1}

def unitVec (e : Op H) :=
  {v : H.V | e v = v ∧ ‖v‖ = 1}

def sepVec (S : Set (Op H)) (e : Op H) (v : H.V) :=
  v ∈ unitVec e ∧ ∀ x ∈ S, x v = 0 → x = 0

def coeff (S : Set (Op H)) (u : Op H) (v w : H.V) (δ : ℝ) :=
  ∃ x ∈ ballOf S, 2 - δ < ‖ω (u v) x - ω w x‖

structure Site (i : Inc) where
  p : Rep i
  e : Op p.H
  D : Set (Op p.H)
  v : p.H.V

namespace Site

variable (s : Site i)

def M := cut s.p.M s.e
def N := cut s.p.N s.e

abbrev tests := ↥(unitVec s.e) × ↥(unitVec s.e)

def far (u : Op s.p.H) (a : s.tests) (δ : ℝ) :=
  coeff s.N u a.1.val a.2.val δ

-- 2.1. The expectation is normal by its vector-functional tests.
/-- Hypotheses of 2.1. A sigma-finite corner, a properly infinite continuous irreducible expected stage with separable predual and a faithful vector state. Ample makes normal positive functionals vector functionals, so the tests on E encode normality. Match with the paper checked by hand. -/
def genuine :=
  proj s.p.M s.e ∧
  (∃ w, sepVec s.M s.e w) ∧
  s.D ⊆ s.M ∧ s.e ∈ s.D ∧
  (∀ x ∈ s.D, star x ∈ s.D) ∧
  s.D = cut (comm (comm s.D)) s.e ∧
  (∀ x ∈ s.M ∩ comm s.D, ∃ z : ℂ, x = z • s.e) ∧
  ¬ typeOne s.D ∧
  (∃ a ∈ s.D, ∃ b ∈ s.D, star a * a = s.e ∧
    star b * b = s.e ∧ star a * b = 0) ∧
  (∃ w : ℕ → s.p.H.V, ∀ ξ : s.p.H.V, ∀ ε : ℝ, 0 < ε →
    ∃ n, ∀ x ∈ ballOf s.D, ‖ω ξ x - ω (w n) x‖ ≤ ε) ∧
  (∃ E : Op s.p.H → Op s.p.H, cpOn s.M s.D E ∧
    (∀ x ∈ s.D, E x = x) ∧
    (∀ x ∈ s.M, E (star x * x) = 0 → x = 0) ∧
    ∀ ξ : s.p.H.V, ∃ η : s.p.H.V, ∀ x ∈ s.M,
      ω ξ (E x) = ω η x) ∧
  sepVec s.D s.e s.v

-- Finite normal-state version of (1).
/-- Net (1) via finite tests. Ample supplies all normal states. Displacement uses Powers-Stormer and weak vanishing uses the cone overlap bounds. Match with the paper checked by hand. -/
def escapes :=
  ∀ F : Finset s.tests, ∀ δ : ℝ, 0 < δ →
    ∃ u, uni s.D s.e u ∧
      (∀ x ∈ ballOf s.D, ‖ω (u s.v) x - ω s.v x‖ ≤ δ) ∧
      ∀ a ∈ F, s.far u a δ

end Site

def Ban (k : Card0) :=
  ∀ (i : Inc), Pair i k → ∀ s : Site i, s.genuine → ¬ s.escapes

-- 1.4, normal-state support, Takesaki I as in 3.2.1.
def Support : Prop :=
  ∀ (i : Inc) (p : Rep i) r, accessible p.M r →
    ∃ e, proj (cut p.M r) e ∧ ∃ v, sepVec (cut p.M e) e v

structure Model {i : Inc} (s : Site i) where
  L : Hilb
  h : L.V
  R : Type
  [alg : CStarAlgebra R]
  ρ : R →⋆ₐ[ℂ] Op L
  σ : Op s.p.H → Op L
  u : R → Op s.p.H
  G : Set R

attribute [instance] Model.alg

abbrev Tol := {δ : ℝ // 0 < δ}

namespace Model

variable {s : Site i} (d : Model s)

def Q := {x : d.R | d.u x ∈ s.D}

-- σ represents M, ρ represents its commutant, u is the opposite map.
/-- Pullback of vector functionals through sigma tests normality because ample realizes normal positive functionals on the corner. Match with the paper checked by hand. -/
def regular :=
  Set.InjOn d.σ s.M ∧ d.σ s.e = 1 ∧
  (∀ x ∈ s.M, d.σ (star x) = star (d.σ x) ∧
    (∀ z : ℂ, d.σ (z • x) = z • d.σ x) ∧
    ∀ y ∈ s.M, d.σ (x+y) = d.σ x + d.σ y ∧
      d.σ (x*y) = d.σ x * d.σ y) ∧
  (∀ ξ : d.L.V, ∃ η : s.p.H.V, ∀ x ∈ s.M,
    ω ξ (d.σ x) = ω η x) ∧
  ‖d.h‖ = 1 ∧ Dense ((fun x => d.σ x d.h) '' s.M) ∧
  (∀ x ∈ s.M, d.σ x d.h = 0 → x = 0) ∧
  Function.Injective d.ρ ∧ range d.ρ = comm (d.σ '' s.M) ∧
  Function.Injective d.u ∧ range d.u = s.M ∧ d.u 1 = s.e ∧
  (∀ x, d.u (star x) = star (d.u x) ∧
    (∀ z : ℂ, d.u (z • x) = z • d.u x) ∧
    ∀ y, d.u (x+y) = d.u x + d.u y ∧
      d.u (x*y) = d.u y * d.u x) ∧
  d.G.Countable ∧ 1 ∈ d.G ∧
  (∀ t ∈ d.G, t ∈ d.Q ∧ star t * t = 1 ∧ t * star t = 1 ∧
    star t ∈ d.G ∧ ∀ y ∈ d.G, t*y ∈ d.G) ∧
  ∀ w ∈ d.Q, star w * w = 1 → w * star w = 1 →
    ∀ F : Finset d.L.V, ∀ δ : Tol, ∃ t ∈ d.G,
      ∀ ξ ∈ F, ‖d.ρ t ξ - d.ρ w ξ‖ < δ.val

def motion :=
  ∀ F : Finset s.tests, ∀ δ : Tol, ∃ t ∈ d.G,
    ‖d.ρ t d.h - d.σ (d.u t) d.h‖ < δ.val ∧
    ∀ a ∈ F, s.far (d.u t) a δ.val

def compB (b : i.B) :=
  d.σ (s.e * s.p.π (i.j b) * s.e)

def χ (b : i.B) := ω d.h (d.compB b)

structure Space (d : Model s) where
  f : i.C → Op d.L
  cp : cpOn univ univ f
  one : f 1 = 1
  onB : ∀ b, f (i.j b) = d.compB b

instance : TopologicalSpace d.Space :=
  TopologicalSpace.induced
    (fun x : d.Space => fun (a : i.C) (v w : d.L.V) =>
      inner ℂ v (x.f a w))
    inferInstance

abbrev CT := Finset (↥(d.G) × Tol)

def column {n : ℕ} (a : Fin n → d.R) :=
  (∀ j, a j ∈ d.Q) ∧ ∑ j, star (a j) * a j = 1

def row {n : ℕ} (a : Fin n → d.R) :=
  ‖∑ j, a j * star (a j)‖

def err (c y : d.R) := ‖d.ρ (y*c - c*y) d.h‖

def passes (F : d.CT) {n : ℕ} (a : Fin n → d.R) :=
  d.column a ∧ ∀ b ∈ F, d.row a < b.2.val ∧
    ∀ x : d.R, ‖x‖ ≤ 1 → d.err b.1.val (jump a x) < b.2.val

def cols (F : d.CT) : Set (d.Space → d.Space) :=
  {f | ∃ n, ∃ a : Fin n → d.R, d.passes F a ∧
    ∀ x b, (f x).f b = jump (fun j => d.ρ (a j)) (x.f b)}

def acts (F : Finset (s.tests × Tol)) : Set (d.Space → d.Space) :=
  {f | ∃ t ∈ d.G,
    (∀ b ∈ F, ‖d.ρ t d.h - d.σ (d.u t) d.h‖ < b.2.val ∧
      s.far (d.u t) b.1 b.2.val) ∧
    ∀ x b, (f x).f b = star (d.ρ t) * x.f b * d.ρ t}

-- The intermediate construction of 2.5.
-- The initial contraction can depend on X after row dilution.
def trial (F : d.CT) :=
  letI := NormedSpace.restrictScalars ℝ ℂ d.R
  ∃ m, ∃ v : Fin m → d.R, ∃ L : d.R, ∃ φ : d.R →+ ℝ,
  ∃ T : d.R →ₗ[ℝ] d.R, ∃ t C K : ℝ, ∃ n : ℕ,
  ∃ l, ∃ a : Fin l → d.R,
    (∀ z, φ z = (ω d.h (d.ρ z)).re) ∧
    L + star L = -(∑ j, star (v j) * v j) ∧
    (∀ z, φ (generator v L z) = 0) ∧
    (∀ z, φ z ≤ ‖z‖) ∧
    0 < t ∧ 0 < n ∧ 0 ≤ K ∧
    (∀ z, ‖z‖ ≤ 1 → ‖T z - z - t • generator v L z‖ ≤ C*t^2) ∧
    d.column a ∧
    (∀ b ∈ F, d.row a < b.2.val ∧
      K * (2 * (2 / ((n : ℝ)*t) + C*t)) < b.2.val ^ 2 ∧
      ∀ y, ‖y‖ ≤ 1 → d.err b.1.val y ^ 2 ≤
        K * ∑ j, φ (star (v j*y - y*v j) * (v j*y - y*v j))) ∧
    ∀ X : d.R, ‖X‖ ≤ 1 → ∃ x : ℕ → d.R,
      (∀ j, T (x j) = x (j+1)) ∧ (∀ j, ‖x j‖ ≤ 1) ∧
      jump a X = (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, x j

def available :=
  ∀ F : d.CT, ∃ n, ∃ a : Fin n → d.R, d.passes F a

theorem columns (ht : ∀ F, d.trial F) : d.available := by
  letI := NormedSpace.restrictScalars ℝ ℂ d.R
  intro F
  obtain ⟨m,v,L,φ,T,t,C,K,n,l,a,_,hL,hφ,bd,pt,pn,pk,err,col,cf,orb⟩ :=
    ht F
  refine ⟨l,a,col,?_⟩
  intro b hb
  obtain ⟨row,small,est⟩ := cf b hb
  refine ⟨row,?_⟩
  intro X hx
  obtain ⟨x,step,bx,ey⟩ := orb X hx
  have av := cesaro T (generator v L) x step bx t C pt err n pn
  have hy : ‖jump a X‖ ≤ 1 := by
    rw [ey]
    exact av.1
  have hg : ‖generator v L (jump a X)‖ ≤ 2 / ((n : ℝ)*t) + C*t := by
    rw [ey]
    exact av.2
  have h := (est _ hy).trans (mul_le_mul_of_nonneg_left
    ((energy v L _ φ hL hφ bd hy).trans
      (mul_le_mul_of_nonneg_left hg (by norm_num))) pk)
  exact lt_of_not_ge fun hn =>
    (not_le_of_gt (h.trans_lt small)) (pow_le_pow_left₀ b.2.prop.le hn 2)

def both :=
  ∃ x : d.Space,
    (∀ F, x ∈ closure ((fun f : d.Space → d.Space => f x) '' d.cols F)) ∧
    (∀ F, x ∈ closure ((fun f : d.Space → d.Space => f x) '' d.acts F))

end Model

def lawful {X J : Type} [TopologicalSpace X]
    (A : Finset J → Set (X → X)) :=
  Antitone A ∧ (∀ j, (A j).Nonempty) ∧ ∀ j f, f ∈ A j → Continuous f

def tailOf {X J : Type} [TopologicalSpace X]
    (A : Finset J → Set (X → X)) (h : lawful A) : Tail X :=
  ⟨J, A, h.1, h.2.1, h.2.2⟩

variable {s : Site i} {d : Model s}

structure Draw (d : Model s) where
  n : ℕ
  m : ℕ
  A : Fin n → Fin m → d.R
  E : (Fin m → ℂ) →ₗ[ℂ] ℂ
  t : ℝ
  r : ℝ
  z : ℝ

namespace Draw

variable (a : Draw d)

def S := ∑ j, a.A j
def Y := star a.S * a.S

-- The summands include their random phases.
-- L is the scalar-tested expectation. L Y = 1 is the 2.8 mean identity.
def valid :=
  (∀ j w, a.A j w ∈ d.Q) ∧
  0 ≤ a.t ∧ 0 ≤ a.r ∧ 0 ≤ a.z ∧
  (Fintype.card (Fin a.n) : ℝ) * a.t = 1 ∧
  (∀ f g : Fin a.m → ℂ, (∀ w, (f w).re ≤ (g w).re) →
    (a.E f).re ≤ (a.E g).re) ∧
  (∀ j k, k ≠ j → ∀ F : d.R → d.R → ℂ,
    a.E (fun w => F (a.A j w) (a.A k w)) =
    a.E (fun w => a.E (fun v => F (a.A j w) (a.A k v)))) ∧
  (∀ j : Fin a.n, ∀ F : (Fin a.n → d.R) → (Fin a.n → d.R) → ℂ,
    let p := fun l => Complex.I ^ (if l = j then 1 else 0 : ℕ)
    a.E (fun w => F (fun l => p l • star (a.A l w)) (fun l => a.A l w)) =
    a.E (fun w => F (fun l => star (a.A l w)) (fun l => p l • a.A l w))) ∧
  ∀ ξ : d.L.V, ‖ξ‖ = 1 →
    ∃ φ : d.R →ₗ[ℂ] ℂ, ∃ L : (Fin a.m → d.R) →ₗ[ℂ] ℂ,
    (∀ x, φ x = ω ξ (d.ρ x)) ∧
    (∀ f, L f = a.E (fun w => φ (f w))) ∧
    φ 1 = 1 ∧ L 1 = 1 ∧ L a.Y = 1 ∧
    (∀ j x, a.E (fun w => φ (x * (star (a.A j w) * a.A j w))) =
      (a.t : ℂ) * φ x) ∧
    (∀ j x, (a.E (fun w => φ
      (star x * a.A j w * (star (a.A j w) * x)))).re ≤
      a.r*a.t * (φ (star x * x)).re) ∧
    ∀ j w x, (φ (star x * a.A j w * (star (a.A j w) * x))).re ≤
      a.z * (φ (star x * x)).re

def variance :=
  ∀ ξ : d.L.V, ‖ξ‖ = 1 →
    (a.E (fun w => ω ξ (d.ρ (((a.Y - 1 : Fin a.m → d.R)^2) w)))).re ≤ a.r + a.z

theorem eq6 (ha : a.valid) : a.variance := by
  obtain ⟨_,ht,hr,hz,hm,mono,pair,rot,v⟩ := ha
  intro ξ hξ
  obtain ⟨φ,L,hφ,hL,u,uL,mean,col,row,bd⟩ := v ξ hξ
  have four := sparse a.A a.E φ a.t a.r a.z ht hr hz hm u
    mono pair rot col row bd
  have sy : a.Y = ∑ j, ∑ k, star (a.A j) * a.A k := by
    rw [Y, S, star_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have bound : (L (a.Y * a.Y)).re - 1 ≤ a.r + a.z := by
    rw [sy]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    simp only [map_sum, Complex.re_sum]
    simp only [hL]
    exact four
  have eq : (a.Y - 1)^2 = a.Y * a.Y - a.Y - a.Y + 1 := by
    noncomm_ring
  have ev (f : Fin a.m → d.R) :
      a.E (fun w => ω ξ (d.ρ (f w))) = L f := by
    simp only [hL, hφ]
  rw [ev ((a.Y - 1 : Fin a.m → d.R)^2), eq, map_add, map_sub, map_sub, mean, uL]
  simpa using bound

def replacement :=
  ∀ F : Finset d.L.V, (∀ ξ ∈ F, ‖ξ‖ = 1) →
  ∀ ε : ℝ, 0 < ε → a.r + a.z < ε^2 →
    ∃ w : Fin a.m → d.R, (∀ j, w j ∈ d.G) ∧
    ∀ ξ ∈ F,
      (a.E (fun j => ((‖d.ρ (w j - a.S j) ξ‖ ^ 2 : ℝ) : ℂ))).re ≤ ε^2

end Draw

theorem countableMC : MC ℵ₀ := by
  refine ⟨Order.succ ℵ₀, ?_, Order.lt_succ _⟩
  intro X _ _ _ _ _ μ hr k _ _ I hi F _ hn he
  by_contra! h
  have hk : k ≤ ℵ₀ := Order.lt_succ_iff.mp h
  letI : Countable I := Cardinal.mk_le_aleph0_iff.mp (hi.trans hk)
  have hz : μ (⋃ i, F i) = 0 := measure_iUnion_null hn
  rw [he, hr.1] at hz
  exact one_ne_zero hz

-- Restricted consistency checks.
theorem zeroCheck (i : Inc) [Subsingleton i.A] :
    i.C ≤ i.B ∧ states i.C = ∅ ∧
    (∀ s : Site i, ¬ s.genuine) ∧
    ∀ p : Rep i, (∀ r, ¬ accessible p.M r) ∧ ExtendsTo p 1 := by
  have h (p : Rep i) : (0 : Op p.H) = 1 :=
    (map_zero p.π).symm.trans
      ((congrArg p.π (Subsingleton.elim 0 1)).trans (map_one p.π))
  have z (p : Rep i) (x : Op p.H) : x = 0 :=
    calc
      x = x * 1 := (mul_one x).symm
      _ = x * 0 := congrArg (x * ·) (h p).symm
      _ = 0 := mul_zero x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _
    rw [Subsingleton.elim x 1]
    exact i.B.one_mem
  · refine Set.Subset.antisymm ?_ (empty_subset _)
    intro α ha
    have e := ha.1.2.1 1 1
    rw [Subsingleton.elim (1 + 1 : i.C) 1, ha.2] at e
    norm_num at e
  · intro s hs
    exact hs.1.2.1 (z s.p s.e)
  intro p
  letI : Subsingleton (Op p.H) :=
    ⟨fun x y => (z p x).trans (z p y).symm⟩
  refine ⟨fun r hr => hr.1.1.2.1 (z p r), fun _ => 0, ?_,
    Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  refine ⟨?_, fun _ _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ => Subsingleton.elim _ _, ?_⟩
  · exact fun _ _ =>
      ⟨fun _ _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · exact fun _ _ _ =>
      ⟨fun _ _ => 0, fun _ _ => Subsingleton.elim _ _⟩

theorem zeroRep (i : Inc) [Subsingleton i.A] : Nonempty (Rep i) := by
  let H : Hilb := { V := EuclideanSpace ℂ (Fin 0) }
  letI : Subsingleton H.V := by
    change Subsingleton (EuclideanSpace ℂ (Fin 0))
    constructor
    intro x y
    ext j
    exact Fin.elim0 j
  letI : Subsingleton (Op H) :=
    ⟨fun f g => ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _⟩
  let π : i.C →⋆ₐ[ℂ] Op H :=
    { toFun := fun _ => 0
      map_zero' := rfl
      map_one' := Subsingleton.elim _ _
      map_add' := fun _ _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      commutes' := fun _ => Subsingleton.elim _ _
      map_star' := fun _ => Subsingleton.elim _ _ }
  refine ⟨⟨H, π, ?_⟩⟩
  intro f hf
  have h := hf 0
  rw [(zeroCheck i).2.1] at h
  exact False.elim h

theorem zeroRed {A : Type} [CStarAlgebra A] [Subsingleton A]
    (B : StarSubalgebra ℂ A) (cb : IsClosed (B : Set A))
    {k : Card0} (hk : ℵ₀ ≤ k) (hb : DenseBound B k) (x : A) :
    x ∈ B ∧ Pair (nested (le_refl B) cb cb) k := by
  refine ⟨?_, hk, hb, hb, ?_⟩
  · rw [Subsingleton.elim x 1]
    exact B.one_mem
  · intro f g _ _ eq
    funext b
    apply eq
    exact ⟨b, rfl⟩

end Kaplansky.R151
