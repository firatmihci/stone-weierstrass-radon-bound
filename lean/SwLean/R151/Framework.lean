module

public import SwLean.R151.Base

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Cardinal ENNReal

namespace Kaplansky.R151

def Compact22 : Prop :=
  ∀ (i : Inc) k, Pair i k → MC k → ∀ s : Site i,
    s.genuine → ∀ d : Model s, d.regular →
    Nonempty d.Space ∧ CompactSpace d.Space ∧ T2Space d.Space

def Columns25 : Prop :=
  ∀ (i : Inc) k, Pair i k → MC k → ∀ s : Site i,
    s.genuine → s.escapes →
    ∃ d : Model s, d.regular ∧ d.motion ∧ ∀ F, d.trial F

def Rules26 : Prop :=
  ∀ (i : Inc) k, Pair i k → MC k → ∀ s : Site i,
    s.genuine → ∀ d : Model s, d.regular →
    d.motion → d.available →
    ∃ hc : lawful d.cols, ∃ hu : lawful d.acts,
    let a := tailOf d.cols hc
    let b := tailOf d.acts hu
    Tail.Rule a a a ∧ Tail.Rule b b b ∧
      Tail.Rule a b a ∧ Tail.Rule b a a

def Polar29 : Prop :=
  ∀ (i : Inc) k, Pair i k → MC k → ∀ s : Site i,
    s.genuine → ∀ d : Model s, d.regular →
    ∀ a : Draw d, a.valid → a.variance → a.replacement

def Law213 : Prop :=
  ∀ (i : Inc) k, Pair i k → MC k → ∀ s : Site i,
    s.genuine → ∀ d : Model s, d.regular → d.both →
    (∀ a : Draw d, a.valid → a.replacement) → Marginal i k d.χ

def Split214 : Prop :=
  ∀ (i : Inc) k, Pair i k → MC k → ∀ s : Site i,
    s.genuine → ∀ d : Model s, d.regular →
    d.χ ∈ states i.B ∧ d.χ ∉ extremePoints ℝ (states i.B)

/-- Sections 4 through 7, 8.1 and [M] Proposition 4.9.
Ban is available for every pair at the same cardinal. -/
def Corners : Prop :=
  ∀ k, MC k → Ban k → ∀ (i : Inc), Pair i k →
    ∀ (p : Rep i) r, accessible p.M r →
    ¬ typeOne (cut p.M r) →
    ∀ e, proj (cut p.M r) e →
      (∃ v, sepVec (cut p.M e) e v) →
      Retract (cut p.N e) (cut p.M e)

def Glue : Prop :=
  ∀ (i : Inc) k, Pair i k → MC k → ∀ p : Rep i,
    (∀ r, accessible p.M r → ExtendsTo p r) → ExtendsTo p 1

theorem common26 (c : Compact22) (r : Rules26)
    {i : Inc} {k : Card0} (hp : Pair i k) (mc : MC k)
    (s : Site i) (hs : s.genuine) (d : Model s)
    (hd : d.regular) (hm : d.motion) (ha : d.available) :
    d.both := by
  obtain ⟨⟨z⟩,hc,h₂⟩ := c i k hp mc s hs d hd
  letI : CompactSpace d.Space := hc
  letI : T2Space d.Space := h₂
  obtain ⟨ca,cb,aa,bb,ab,ba⟩ := r i k hp mc s hs d hd hm ha
  exact Tail.common (tailOf d.cols ca) (tailOf d.acts cb)
    aa bb ab ba z

theorem exclusion (pur : Purity) (c : Compact22) (c₁ : Columns25)
    (r : Rules26) (u : Polar29) (l : Law213) (sp : Split214)
    (k : Card0) (mc : MC k) : Ban k := by
  intro i hp s hs he
  obtain ⟨d,hd,hm,t⟩ := c₁ i k hp mc s hs he
  have h := common26 c r hp mc s hs d hd hm (d.columns t)
  obtain ⟨hc,hn⟩ := sp i k hp mc s hs d hd
  exact noMarginal pur i k hp mc d.χ hc hn
    (l i k hp mc s hs d hd h
      (fun a ha => u i k hp mc s hs d hd a ha (a.eq6 ha)))

theorem theorem83
    (red : Red) (pur : Purity) (c : Compact22) (a : Columns25)
    (r : Rules26) (u : Polar29) (l : Law213) (sp : Split214)
    (univRep : Universal) (sup : Support) (co : Corners)
    (amp : Amplify) (atI : Atomic) (g : Glue) (hfix : Fixing)
    {A : Type} [CStarAlgebra A] (B : StarSubalgebra ℂ A)
    (cb : IsClosed (B : Set A)) (sep : Separates (B : Set A))
    {k m : Card0} (hd : DenseBound B k) (hk : ℵ₀ ≤ k)
    (lt : k < m) (hm : RadonLower m) : B = ⊤ := by
  have mc : MC k := ⟨m,hm,lt⟩
  have ban := exclusion pur c a r u l sp k mc
  have sa (x : A) (sx : star x = x) : x ∈ B := by
    obtain ⟨C,h,cc,hx,hp⟩ := red A B cb sep k hk hd x sx
    let i := nested h cb cc
    have sub : i.C ≤ i.B := by
      apply hfix i k hp mc
      obtain ⟨p⟩ := univRep i
      refine ⟨p, g i k hp mc p ?_⟩
      intro z hz
      by_cases t : typeOne (cut p.M z)
      · exact atI i p z hz t
      obtain ⟨e,he,hs⟩ := sup i p z hz
      exact amp i p z hz e he (co k mc ban i hp p z hz t e he hs)
    exact sub hx
  apply top_unique
  intro x _
  have y := sa (x + star x) (by rw [star_add,star_star,add_comm])
  have z := sa (Complex.I • (x - star x)) (by
    rw [star_smul,star_sub,star_star,Complex.star_def,Complex.conj_I,
      neg_smul,← smul_neg,neg_sub])
  have w := B.smul_mem z (-Complex.I)
  rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] at w
  have m := B.smul_mem (B.add_mem y w) ((2 : ℂ)⁻¹)
  have eq : x + star x + (x - star x) = (2 : ℂ) • x := by
    rw [two_smul]
    abel
  rw [eq,smul_smul,inv_mul_cancel₀ (by norm_num),one_smul] at m
  exact m

section

variable {i : Inc} {s : Site i}

/-- Upper level set of the centred defect via CP minorants.
Formula (2) identifies the tested value with the scalar defect. -/
def Model.event (d : Model s) (b : i.B) (n : ℕ) : Set d.Space :=
  {x | ∃ T : i.C → Op d.L, cpOn univ univ T ∧
    cpOn univ univ (x.f - T) ∧
    1 / ((n : ℝ)+1) ≤
      ‖ω d.h (T 1 * d.compB b) - ω d.h (T 1) * d.χ b‖}

/-- Sections 2.7 to 2.13, producing the single law before
the simultaneous choice. -/
def BuildLaw : Prop :=
  ∀ (i : Inc) k, Pair i k → MC k → ∀ s : Site i, s.genuine →
    ∀ d : Model s, d.regular → d.both →
    (∀ a : Draw d, a.valid → a.replacement) →
    letI : MeasurableSpace d.Space := borel d.Space
    ∃ ν : Measure d.Space, RadonProb ν ∧
      ∀ b n, ν (d.event b n) = 0

/-- State-space bounds, dilation, cyclicity and identification
of CP minorants with scalar minorants. No common returns used. -/
def Identify : Prop :=
  ∀ (i : Inc) k, Pair i k → MC k → ∀ s : Site i, s.genuine →
    ∀ d : Model s, d.regular →
    CompactSpace (K i) ∧ WeightBound (K i) k ∧
    ∃ P : d.Space → K i, Continuous P ∧
      (∀ x a, (P x).val a = ω d.h (x.f a)) ∧
      ∀ b n, IsClosed (bad i d.χ b n) ∧
        P ⁻¹' bad i d.χ b n = d.event b n

theorem lawOf (l : BuildLaw) (j : Identify) : Law213 := by
  intro i k hp mc s hs d hd both rep
  letI : MeasurableSpace d.Space := borel d.Space
  letI : BorelSpace d.Space := ⟨rfl⟩
  letI : MeasurableSpace (K i) := borel (K i)
  letI : BorelSpace (K i) := ⟨rfl⟩
  obtain ⟨ν,hν,hz⟩ := l i k hp mc s hs d hd both rep
  obtain ⟨hc,hw,P,ct,_,hb⟩ := j i k hp mc s hs d hd
  refine ⟨hc,hw,ν.map P,⟨?_,?_⟩,?_⟩
  · rw [Measure.map_apply ct.measurable MeasurableSet.univ,
      preimage_univ,hν.1]
  · intro S hS r hr
    rw [Measure.map_apply ct.measurable hS] at hr
    obtain ⟨t,ht,co,lt⟩ := hν.2 _ (ct.measurable hS) r hr
    refine ⟨P '' t,image_subset_iff.mpr ht,co.image ct,?_⟩
    rw [Measure.map_apply ct.measurable (co.image ct).isClosed.measurableSet]
    exact lt.trans_le (measure_mono fun x hx => ⟨x,hx,rfl⟩)
  · intro b n
    obtain ⟨cl,eq⟩ := hb b n
    exact ⟨cl,by rw [Measure.map_apply ct.measurable cl.measurableSet,
      eq,hz]⟩

end

namespace Site

variable {i j : Inc} (s : Site i)

/-- A good stage may be finite. The two-isometry requirement
of genuine is intentionally absent here. Match with the paper checked by hand. -/
def good :=
  proj s.p.M s.e ∧ (∃ w, sepVec s.M s.e w) ∧
  s.D ⊆ s.M ∧ s.e ∈ s.D ∧
  (∀ x ∈ s.D, star x ∈ s.D) ∧
  s.D = cut (comm (comm s.D)) s.e ∧
  (∀ x ∈ s.M ∩ comm s.D, ∃ z : ℂ, x = z • s.e) ∧
  ¬ typeOne s.D ∧
  (∃ w : ℕ → s.p.H.V, ∀ ξ : s.p.H.V, ∀ ε : ℝ, 0 < ε →
    ∃ n, ∀ x ∈ ballOf s.D, ‖ω ξ x - ω (w n) x‖ ≤ ε) ∧
  (∃ E : Op s.p.H → Op s.p.H, cpOn s.M s.D E ∧
    (∀ x ∈ s.D, E x = x) ∧
    (∀ x ∈ s.M, E (star x * x) = 0 → x = 0) ∧
    ∀ ξ : s.p.H.V, ∃ η : s.p.H.V, ∀ x ∈ s.M,
      ω ξ (E x) = ω η x) ∧
  sepVec s.D s.e s.v

/-- State stabilizer. Match with the paper checked by hand. -/
def fixedBy (v : s.p.H.V) (u : Op s.p.H) :=
  uni s.D s.e u ∧ ∀ x ∈ s.D, ω v (star u*x*u) = ω v x

/-- Any normal equivariant CP map satisfying the listed clauses. Scalar and identity maps can qualify. Match with the paper checked by hand. -/


def transfer (v : s.p.H.V) (t : Site j) :=
  ∃ F : Op s.p.H → Op t.p.H, cpOn s.N t.N F ∧ F s.e = t.e ∧
    (∀ ξ : t.p.H.V, ∃ η : s.p.H.V, ∀ x ∈ s.N, ω ξ (F x) = ω η x) ∧
    (∀ x ∈ s.D, F x ∈ t.D ∧ ω t.v (F x) = ω v x) ∧
    ∀ u, s.fixedBy v u → ∃ w, t.fixedBy t.v w ∧
      ∀ x ∈ s.N, F (star u*x*u) = star w * F x * w

/-- Invariant vector-state extensions. Match with the paper checked by hand. -/
def extensions :=
  ∀ v ∈ unitVec s.e, ∃ z ∈ unitVec s.e,
    (∀ x ∈ s.D, ω z x = ω v x) ∧
    ∀ u, s.fixedBy v u → ∀ x ∈ s.N, ω z (star u*x*u) = ω z x

/-- Projection equivalence and approximate transitivity used
on the III₁ branch, expressed without an external type label. Match with the paper checked by hand. -/
def transitiveStage :=
  s.genuine ∧
  (∀ p, proj s.D p → ∃ a ∈ s.D, star a*a = s.e ∧ a*star a = p) ∧
  ∀ v, sepVec s.D s.e v → ∀ w, sepVec s.D s.e w →
    ∀ δ : Tol, ∃ u, uni s.D s.e u ∧
      ∀ x ∈ ballOf s.D, ‖ω (u v) x - ω w x‖ ≤ δ.val

end Site

def Stabilize : Prop :=
  ∀ (i : Inc) k, Pair i k → MC k → ∀ s : Site i, s.good →
    ∀ v ∈ unitVec s.e, ∃ j, Pair j k ∧
      ∃ t : Site j, t.genuine ∧ s.transfer v t

def InvariantR : Prop :=
  ∀ (i : Inc) k, Pair i k → MC k → ∀ (s : Site i), s.good →
    (∀ v ∈ unitVec s.e, ∃ j, Pair j k ∧ ∃ t : Site j, t.genuine ∧
       ¬ t.escapes ∧ s.transfer v t) → s.extensions

def SemifiniteR : Prop :=
  ∀ (i : Inc) k, Pair i k → MC k → ∀ (s : Site i), s.good → ¬ s.transitiveStage →
    s.extensions → Retract s.N s.D

def IIIoneR : Prop :=
  ∀ (i : Inc) k, Pair i k → MC k → ∀ (s : Site i), s.transitiveStage →
    ¬ s.escapes → Retract s.N s.D

def ExhaustR : Prop :=
  ∀ (i : Inc) k, Pair i k → MC k → ∀ (p : Rep i) r, accessible p.M r →
    ¬ typeOne (cut p.M r) →
    ∀ e, proj (cut p.M r) e → (∃ v, sepVec (cut p.M e) e v) →
    (∀ D v, (⟨p,e,D,v⟩ : Site i).good → Retract (cut p.N e) D) →
    Retract (cut p.N e) (cut p.M e)

theorem cornersR (a : Stabilize) (b : InvariantR) (c : SemifiniteR)
    (d : IIIoneR) (f : ExhaustR) : Corners := by
  intro k mc ban i hp p r hr nt e he hv
  apply f i k hp mc p r hr nt e he hv
  intro D v hg
  let s : Site i := ⟨p,e,D,v⟩
  by_cases h : s.transitiveStage
  · exact d i k hp mc s h (ban i hp s h.1)
  apply c i k hp mc s hg h
  apply b i k hp mc s hg
  intro w hw
  obtain ⟨j,hj,t,ht,tr⟩ := a i k hp mc s hg w hw
  exact ⟨j,hj,t,ht,ban j hj t ht,tr⟩

theorem cornersOf (a : Stabilize) (b : InvariantR) (c : SemifiniteR)
    (d : IIIoneR) (f : ExhaustR) : Corners := cornersR a b c d f

end Kaplansky.R151
