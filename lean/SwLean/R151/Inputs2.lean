module

public import SwLean.R151.Inputs

@[expose] public section
noncomputable section

open Set
open scoped Cardinal

namespace Kaplansky.R151

set_option maxHeartbeats 1800000

variable {i : Inc} {s : Site i} {d : Model s}

theorem tower (hs : s.genuine) (hd : d.regular) (n : ℕ) :
    ∃ w : Fin n → d.R, ∀ j k,
      star (w j)*w k = if j = k then 1 else 0 := by
  obtain ⟨_,_,sub,_,sc,_,_,_,⟨a,ha,b,hb,aa,bb,ab⟩,_⟩ := hs
  obtain ⟨_,_,_,_,_,_,_,_,_,inj,onto,o,U,_⟩ := hd
  obtain ⟨r,hr⟩ : star a ∈ range d.u := by
    rw [onto]
    exact sub (sc _ ha)
  obtain ⟨t,ht⟩ : star b ∈ range d.u := by
    rw [onto]
    exact sub (sc _ hb)
  have z : d.u 0 = 0 := by simpa using (U 1).2.1 0
  have c (x y) : d.u (star x*y) = d.u y*star (d.u x) := by
    rw [((U _).2.2 _).2,(U _).1]
  have rr : star r*r = 1 := inj (by rw [c,hr,star_star,aa,o])
  have tt : star t*t = 1 := inj (by rw [c,ht,star_star,bb,o])
  have tr : star t*r = 0 := inj (by rw [c,hr,ht,star_star,ab,z])
  have rt : star r*t = 0 := by
    simpa [star_mul] using congrArg star tr
  have p (x) : star (t*x)*r = 0 := by
    rw [star_mul,mul_assoc,tr,mul_zero]
  have q (x y) : star (t*x)*(t*y) = star x*y := by
    rw [star_mul,mul_assoc,← mul_assoc (star t),tt,one_mul]
  have l (y) : star r*(t*y) = 0 := by
    rw [← mul_assoc,rt,zero_mul]
  induction n with
  | zero => exact ⟨0,fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨Fin.cons r (fun j => t*w j),?_⟩
    intro j k
    cases j using Fin.cases <;> cases k using Fin.cases <;>
      simp only [Fin.cons_zero,Fin.cons_succ,p,q,l,rr,hw] <;> simp
    exact fun h => (Fin.succ_ne_zero _ h.symm).elim

/-- A finite diagonal amplification and its compression. -/
theorem jbound {R : Type} [CStarAlgebra R] {n : ℕ}
    (w a : Fin n → R)
    (h : ∀ j k, star (w j)*w k = if j = k then 1 else 0)
    (x : R) :
    ‖jump a x‖ ≤ ‖∑ j, star (a j)*a j‖ * ‖x‖ := by
  let c := ∑ j, w j*a j
  let D := fun y : R => ∑ j, w j*y*star (w j)
  have p (j) : star c*w j = star (a j) := by
    simp [c,star_sum,star_mul,Finset.sum_mul,mul_assoc,h,mul_ite]
  have q (y j) : D y*w j = w j*y := by
    simp [D,Finset.sum_mul,mul_assoc,h,mul_ite]
  let f : NonUnitalStarAlgHom ℂ R R :=
    { toFun := D
      map_zero' := by simp [D]
      map_add' := by
        intros
        simp [D,mul_add,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intros
        simp [D,smul_mul_assoc,mul_smul_comm,Finset.smul_sum]
      map_star' := by
        intros
        simp [D,star_sum,star_mul,mul_assoc]
      map_mul' := by
        intro y z
        change D (y*z) = D y*D z
        conv_rhs => rhs; unfold D
        conv_lhs => unfold D
        simp only [Finset.mul_sum,← mul_assoc,q] }
  have b : ‖D x‖ ≤ ‖x‖ := NonUnitalStarAlgHom.norm_apply_le f x
  have t : star c*c = ∑ j, star (a j)*a j := by
    conv_lhs => rhs; unfold c
    simp only [Finset.mul_sum,← mul_assoc,p]
  have u : star c*(D x*c) = jump a x := by
    conv_lhs => rhs; rhs; unfold c
    simp only [Finset.mul_sum,← mul_assoc (D x),q]
    simp only [jump,← mul_assoc,p]
  rw [← t,← u]
  calc
    _ ≤ ‖star c‖ * (‖x‖ * ‖c‖) :=
      (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right b (norm_nonneg _)))
          (norm_nonneg _))
    _ = _ := by
      rw [CStarRing.norm_star_mul_self,norm_star]
      ring

theorem lawful26 (hs : s.genuine) (hd : d.regular)
    (hm : d.motion) (hv : d.available)
    (iso : ∀ n, ∃ w : Fin n → d.R, ∀ j k,
      star (w j)*w k = if j = k then 1 else 0) :
    lawful d.cols ∧ lawful d.acts := by
  classical
  obtain ⟨⟨he,_,_,ee⟩,_⟩ := hs
  obtain ⟨_,_,_,_,_,_,_,_,com,_,_,_,_,_,_,G,_⟩ := hd
  have make {m} (v : Fin m → d.R) (h : d.column v) :
      ∃ f : d.Space → d.Space, ∀ x c,
        (f x).f c = jump (fun j => d.ρ (v j)) (x.f c) := by
    let V := fun j => d.ρ (v j)
    have one : ∑ j, star (V j)*V j = 1 := by
      simpa [V,map_sum,map_star,map_mul] using congrArg d.ρ h.2
    have cp (x : d.Space) :
        cpOn univ univ (fun c => jump V (x.f c)) := by
      refine ⟨fun _ _ => trivial,?_,?_,?_⟩
      · intro c hc y hy
        simp only [x.cp.2.1 c hc y hy,jump,mul_add,add_mul,
          Finset.sum_add_distrib]
      · intro t y hy
        simp only [x.cp.2.2.1 t y hy,jump,mul_smul_comm,
          smul_mul_assoc,Finset.smul_sum]
      intro n A hA
      obtain ⟨B,hB⟩ := x.cp.2.2.2 n A hA
      obtain ⟨w,hw⟩ := iso m
      have p (j k) (X Y : Op d.L) :
          star (d.ρ (w j)*X)*(d.ρ (w k)*Y) =
            if j = k then star X*Y else 0 := by
        rw [star_mul,mul_assoc,← mul_assoc (star (d.ρ (w j))),
          ← map_star,← map_mul,hw]
        split <;> simp
      refine ⟨fun r j => ∑ t, d.ρ (w t)*(B r j*V t),?_⟩
      intro j k
      simp only [jump,hB,star_sum,Finset.sum_mul,Finset.mul_sum,p]
      rw [Finset.sum_comm]
      simp [star_mul,mul_assoc]
    have un (x : d.Space) : jump V (x.f 1) = 1 := by
      simpa [jump,x.one] using one
    have fix (x : d.Space) (y : i.B) :
        jump V (x.f (i.j y)) = d.compB y := by
      have hy : s.p.b y ∈ s.p.M := fun t ht => (ht _ ⟨y,rfl⟩).symm
      have cy : d.compB y ∈ d.σ '' s.M := by
        refine ⟨s.e*s.p.b y*s.e,⟨?_,?_⟩,rfl⟩
        · intro t ht
          rw [mul_assoc,he t ht,← mul_assoc,mul_assoc s.e (s.p.b y) t,
            hy t ht,← mul_assoc,he t ht]
          simp only [mul_assoc]
        · simp only [← mul_assoc,ee]
          simp only [mul_assoc,ee]
      rw [x.onB]
      unfold jump
      calc
        _ = (∑ j, star (V j)*V j)*d.compB y := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro j _
          have c : V j ∈ comm (d.σ '' s.M) := by
            rw [← com]
            exact ⟨v j,rfl⟩
          rw [mul_assoc,mul_assoc,c _ cy]
        _ = _ := by rw [one,one_mul]
    exact ⟨fun x => ⟨_,cp x,un x,fix x⟩,fun _ _ => rfl⟩
  have ev : Continuous (fun x : d.Space =>
      fun (c : i.C) (v w : d.L.V) =>
        inner ℂ v (x.f c w)) := continuous_induced_dom
  have ct {m} (V : Fin m → Op d.L) (f : d.Space → d.Space)
      (h : ∀ x c, (f x).f c = jump V (x.f c)) : Continuous f := by
    apply continuous_induced_rng.mpr
    refine continuous_pi fun c => continuous_pi fun v =>
      continuous_pi fun w => ?_
    let E : Op d.L →+ ℂ :=
      { toFun := fun y => inner ℂ v (y w)
        map_zero' := by simp
        map_add' := by intros; simp [inner_add_right] }
    change Continuous (fun x : d.Space => E ((f x).f c))
    simp only [h,jump,map_sum]
    first
    | apply continuous_finsetSum
    | apply continuous_finset_sum
    intro j _
    change Continuous (fun x : d.Space =>
      inner ℂ v (star (V j) (x.f c (V j w))))
    simp only [ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    exact (continuous_apply (V j w)).comp
      ((continuous_apply (V j v)).comp ((continuous_apply c).comp ev))
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · rintro F H h f ⟨m,v,⟨p,q⟩,e⟩
    exact ⟨m,v,⟨p,fun b hb => q b (h hb)⟩,e⟩
  · intro F
    obtain ⟨m,v,p⟩ := hv F
    obtain ⟨f,h⟩ := make v p.1
    exact ⟨f,m,v,p,h⟩
  · rintro F f ⟨m,v,_,h⟩
    exact ct _ f h
  · rintro F H h f ⟨t,p,q,e⟩
    exact ⟨t,p,fun b hb => q b (h hb),e⟩
  · intro F
    obtain ⟨δ,h⟩ : ∃ δ : Tol, ∀ b ∈ F, δ.val ≤ b.2.val := by
      induction F using Finset.induction_on with
      | empty => exact ⟨⟨1,zero_lt_one⟩,by simp⟩
      | @insert y F _ ih =>
        obtain ⟨δ,h⟩ := ih
        refine ⟨⟨_,lt_min y.2.prop δ.prop⟩,?_⟩
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | h'
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (h _ h')
    obtain ⟨t,ht,u,p⟩ := hm (F.image Prod.fst) δ
    obtain ⟨q,o,_⟩ := G t ht
    obtain ⟨f,hf⟩ := make (fun _ : Fin 1 => t)
      ⟨fun _ => q,by simp [o]⟩
    refine ⟨f,t,ht,?_,by simpa [jump] using hf⟩
    intro b hb
    obtain ⟨x,hx,r⟩ := p b.1 (Finset.mem_image_of_mem _ hb)
    exact ⟨u.trans_le (h b hb),x,hx,
      (sub_le_sub_left (h b hb) _).trans_lt r⟩
  · rintro F f ⟨t,_,_,h⟩
    exact ct (fun _ : Fin 1 => d.ρ t) f (by simpa [jump] using h)

def Realizes (d : Model s) {n : ℕ} (a : Fin n → d.R)
    (f : d.Space → d.Space) :=
  ∀ x b, (f x).f b = jump (fun j => d.ρ (a j)) (x.f b)

theorem combine (hs : s.genuine) (hd : d.regular)
    {n m : ℕ} {a : Fin n → d.R} {b : Fin m → d.R}
    {f g : d.Space → d.Space} (ca : d.column a) (cb : d.column b)
    (fa : Realizes d a f) (gb : Realizes d b g) :
    ∃ l, ∃ c : Fin l → d.R, d.column c ∧ Realizes d c (f ∘ g) ∧
      d.row c ≤ d.row b * d.row a ∧
      ∀ x, jump c x = jump a (jump b x) := by
  obtain ⟨w,hw⟩ := tower hs hd m
  have ee := hs.1.2.2.2
  obtain ⟨_,_,_,_,_,cl,_⟩ := hs
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,op,_⟩ := hd
  let e := Fintype.equivFin (Fin n × Fin m)
  let c := fun j => b (e.symm j).2 * a (e.symm j).1
  have sum {T : Type} [AddCommMonoid T] (P : d.R → T) :
      (∑ j, P (c j)) = ∑ j, ∑ k, P (b k * a j) :=
    (Equiv.sum_comp e.symm (fun p => P (b p.2 * a p.1))).trans
      (Fintype.sum_prod_type _)
  refine ⟨_,c,⟨?_,?_⟩,?_,?_,?_⟩
  · intro j
    change d.u (b (e.symm j).2 * a (e.symm j).1) ∈ s.D
    rw [((op _).2.2 _).2]
    have mul (x y) (hx : x ∈ s.D) (hy : y ∈ s.D) : x*y ∈ s.D := by
      rw [cl] at hx hy ⊢
      refine ⟨?_,?_⟩
      · intro z hz
        rw [mul_assoc,hy.1 z hz,← mul_assoc,hx.1 z hz,mul_assoc]
      rw [← hx.2,← hy.2]
      simp only [← mul_assoc,ee]
      simp only [mul_assoc,ee]
    exact mul _ _ (ca.1 _) (cb.1 _)
  · rw [sum (fun x => star x*x)]
    calc
      _ = ∑ j, star (a j) * (∑ k, star (b k)*b k) * a j := by
        simp only [star_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      _ = 1 := by simp only [cb.2,mul_one,ca.2]
  · intro x y
    rw [Function.comp_apply,fa _ _,gb _ _]
    unfold jump
    rw [sum (fun z => star (d.ρ z) * x.f y * d.ρ z)]
    simp only [map_mul,star_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  · have h := jbound w (fun k => star (b k)) hw
      (∑ j, a j * star (a j))
    have r : (∑ j, c j * star (c j)) =
        jump (fun k => star (b k)) (∑ j, a j * star (a j)) := by
      rw [sum (fun z => z*star z),Finset.sum_comm]
      simp only [jump,star_mul,star_star,Finset.sum_mul,
        Finset.mul_sum,mul_assoc]
    unfold Model.row
    rw [r]
    simpa only [star_star] using h
  · intro x
    unfold jump
    rw [sum (fun z => star z*x*z)]
    simp only [star_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]

theorem keep {H : Hilb} {U e : Op H} (a : star U*U = e)
    (v : H.V) (h : e v = v) : ‖U v‖ = ‖v‖ := by
  have t := ωsq v U
  rw [a,show ω v e = ω v (star (1 : Op H)*1) by simp [ω,h],ωsq] at t
  have q : ‖v‖^2 = ‖U v‖^2 := Complex.ofReal_injective t
  nlinarith [norm_nonneg v,norm_nonneg (U v)]

theorem zz (hs : s.genuine) (hd : d.regular) (c : lawful d.acts) :
    Tail.Rule (tailOf d.acts c) (tailOf d.acts c)
      (tailOf d.acts c) := by
  classical
  obtain ⟨_,o,A,_,_,_,_,_,C,_,R,O,B,_,_,G,_⟩ := hd
  have m (x) : d.u x ∈ s.M := by
    rw [← R]
    exact mem_range_self x
  have n (x) : d.u x ∈ s.p.N := by
    intro y hy
    apply (m x).1 y
    rintro _ ⟨b,rfl⟩
    exact hy _ ⟨i.j b,rfl⟩
  have l (x) : s.e*d.u x = d.u x := by
    rw [← (m x).2,← mul_assoc,← mul_assoc,hs.1.2.2.2]
  let H (b : s.tests × Tol) : Tol := ⟨b.2.val/2,half_pos b.2.prop⟩
  let firstTest (b : s.tests × Tol) : s.tests × Tol := (b.1,H b)
  change ∀ F : Finset (s.tests × Tol), ∃ I : Finset (s.tests × Tol),
    ∀ f ∈ d.acts I, ∃ J : Finset (s.tests × Tol),
      ∀ g ∈ d.acts J, f ∘ g ∈ d.acts F
  intro F
  refine ⟨F.image firstTest,?_⟩
  rintro f ⟨t,ht,ft,ef⟩
  let U := d.u t
  have v : star U*U = s.e := by
    unfold U
    rw [← (B t).1,← ((B t).2.2 _).2,(G t ht).2.2.1,O]
  have w : star (star U)*star U = s.e := by
    unfold U
    rw [star_star,← (B t).1,← ((B (star t)).2.2 _).2,
      (G t ht).2.1,O]
  have r : star U*s.e = star U := by
    simpa only [U,star_mul,hs.1.2.2.1] using congrArg star (l t)
  let p (a : ↥(unitVec s.e)) : ↥(unitVec s.e) :=
    ⟨star U a.val, congrArg (fun z : Op s.p.H => z a.val)
      (show s.e*star U = star U by
        unfold U
        rw [← (B t).1,l]),
      (keep w _ a.prop.1).trans a.prop.2⟩
  let secondTest (b : s.tests × Tol) : s.tests × Tol :=
    ((b.1.1,p b.1.2),H b)
  refine ⟨F.image secondTest,?_⟩
  rintro g ⟨y,hy,gy,eg⟩
  refine ⟨y*t,(G y hy).2.2.2.2 _ ht,?_,?_⟩
  · intro b hb
    obtain ⟨h,_⟩ := ft (firstTest b) (Finset.mem_image_of_mem firstTest hb)
    obtain ⟨k,x,⟨hx,bx⟩,far⟩ := gy (secondTest b)
      (Finset.mem_image_of_mem secondTest hb)
    rw [((B y).2.2 t).2]
    constructor
    · have a : d.ρ y*d.σ U = d.σ U*d.ρ y :=
        (show d.ρ y ∈ comm (d.σ '' s.M) by
          rw [← C]
          exact mem_range_self y) _ ⟨_,m t,rfl⟩
      have b₁ : star (d.ρ y)*d.ρ y = 1 := by
        rw [← map_star,← map_mul,(G y hy).2.1,map_one]
      have su : star U ∈ s.M := by
        unfold U
        rw [← (B t).1]
        exact m _
      have b₂ : star (d.σ U)*d.σ U = 1 := by
        rw [← (A _ (m t)).1,← ((A _ su).2.2 _ (m t)).2,v,o]
      rw [map_mul,((A _ (m t)).2.2 _ (m y)).2,
        ← sub_add_sub_cancel _ ((d.ρ y*d.σ U) d.h)]
      apply (norm_add_le _ _).trans_lt
      change ‖d.ρ y (d.ρ t d.h) - d.ρ y (d.σ U d.h)‖ +
        ‖(d.ρ y*d.σ U) d.h - d.σ U (d.σ (d.u y) d.h)‖ < _
      rw [← map_sub,keep b₁ _ rfl,a,mul_apply_eq_comp,
        ← map_sub,keep b₂ _ rfl]
      exact (add_lt_add h k).trans_eq (add_halves _)
    · have q : ‖star U * U‖ = ‖U‖ * ‖U‖ :=
        CStarRing.norm_star_mul_self
      have e : ‖star s.e * s.e‖ = ‖s.e‖ * ‖s.e‖ :=
        CStarRing.norm_star_mul_self
      rw [v] at q
      rw [hs.1.2.2.1,hs.1.2.2.2] at e
      have ne : ‖s.e‖ ≤ 1 := by
        nlinarith only [e,sq_nonneg (‖s.e‖ - 1)]
      have u : ‖U‖ ≤ 1 := by
        nlinarith only [q,ne,sq_nonneg (‖U‖ - 1)]
      refine ⟨U*x*star U,⟨⟨?_,?_⟩,?_⟩,?_⟩
      · intro z hz
        unfold U
        rw [← (B t).1,mul_assoc,n (star t) z hz,
          ← mul_assoc,mul_assoc _ x z,hx.1 z hz,← mul_assoc,n t z hz]
        simp only [mul_assoc]
      · unfold U
        rw [← mul_assoc,← mul_assoc,l,mul_assoc _ (star _) s.e,r]
      · calc
          _ ≤ ‖U*x‖ * ‖star U‖ := norm_mul_le _ _
          _ ≤ ‖U*x‖ := mul_le_of_le_one_right
            (norm_nonneg _) (by rw [norm_star]; exact u)
          _ ≤ ‖U‖ * ‖x‖ := norm_mul_le _ _
          _ ≤ 1 := (mul_le_of_le_one_right (norm_nonneg _) bx).trans u
      · have P (z) : ω z (U*x*star U) = ω (star U z) x := by
          simp only [ω,mul_apply_eq_comp,
            ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_left]
        have uv : star U*(d.u t*d.u y) = d.u y := by
          rw [← mul_assoc,v,l]
        have uv' (z) : star U ((d.u t*d.u y) z) = d.u y z :=
          congrArg (fun a : Op s.p.H => a z) uv
        rw [P,P,uv']
        exact lt_trans (sub_lt_sub_left (half_lt_self b.2.prop) _) far
  · intro z b
    simp only [Function.comp_apply,ef,eg,map_mul,star_mul,mul_assoc]

theorem rulesProof : Rules26 := by
  classical
  intro i k hp mc s hs d hd hm ha
  obtain ⟨ca,cz⟩ := lawful26 hs hd hm ha (tower hs hd)
  obtain ⟨_,_,_,_,nh,_,_,_,_,_,_,_,_,_,og,G,_⟩ := id hd
  letI : Nontrivial d.R := ⟨⟨1,0,by
    intro h
    have x := congrArg (fun a => d.ρ a d.h) h
    simp only [map_one,map_zero] at x
    change d.h = 0 at x
    simp [x] at nh⟩⟩
  have unit (t) (ht : t ∈ d.G) :
      d.column (fun _ : Fin 1 => t) ∧
      d.row (fun _ : Fin 1 => t) = 1 := by
    obtain ⟨q,p,r,_⟩ := G t ht
    exact ⟨⟨fun _ => q,by simp [p]⟩,by simp [Model.row,r]⟩
  have post {F : d.CT} {f g : d.Space → d.Space} (hf : f ∈ d.cols F)
      {m} {b : Fin m → d.R} (cb : d.column b)
      (h : d.row b ≤ 1) (gb : Realizes d b g) :
      f ∘ g ∈ d.cols F := by
    obtain ⟨n,a,⟨p,q⟩,fa⟩ := hf
    obtain ⟨l,c,u,v,r,j⟩ := combine hs hd p cb fa gb
    refine ⟨l,c,⟨u,?_⟩,v⟩
    intro y hy
    obtain ⟨a₀,a₁⟩ := q y hy
    refine ⟨(r.trans (mul_le_of_le_one_left (norm_nonneg _) h)).trans_lt a₀,?_⟩
    intro x hx
    rw [j]
    apply a₁
    obtain ⟨w,hw⟩ := tower hs hd m
    have z := jbound w b hw x
    rw [cb.2,norm_one,one_mul] at z
    exact z.trans hx
  refine ⟨ca,cz,?_,zz hs hd cz,?_,?_⟩
  · intro F
    refine ⟨F,?_⟩
    intro f hf
    let a : ↥d.G × Tol := (⟨1,og⟩,⟨1,zero_lt_one⟩)
    refine ⟨{a},?_⟩
    rintro g ⟨_,b,⟨p,q⟩,e⟩
    exact post hf p (q a (Finset.mem_singleton_self a)).1.le e
  · intro F
    refine ⟨F,?_⟩
    intro f hf
    refine ⟨∅,?_⟩
    rintro g ⟨t,ht,_,e⟩
    exact post hf (unit t ht).1 (unit t ht).2.le
      (by simpa [Realizes,jump] using e)
  · change ∀ F : d.CT, ∃ I : Finset (s.tests × Tol),
      ∀ f ∈ d.acts I, ∃ J : d.CT, ∀ g ∈ d.cols J, f ∘ g ∈ d.cols F
    intro F
    refine ⟨∅,?_⟩
    rintro f ⟨t,ht,_,e⟩
    let h (b : ↥d.G × Tol) : Tol := ⟨_,half_pos b.2.prop⟩
    let p (b : ↥d.G × Tol) : ↥d.G × Tol := (⟨t,ht⟩,h b)
    let q (b : ↥d.G × Tol) : ↥d.G × Tol :=
      (⟨t*b.1.val,(G t ht).2.2.2.2 _ b.1.prop⟩,h b)
    refine ⟨F.image p ∪ F.image q,?_⟩
    rintro g ⟨m,a,⟨pa,qa⟩,ga⟩
    obtain ⟨ct,rt⟩ := unit t ht
    have fe : Realizes d (fun _ : Fin 1 => t) f := by
      simpa [Realizes,jump] using e
    obtain ⟨l,c,u,v,r,j⟩ := combine hs hd ct pa fe ga
    rw [rt,mul_one] at r
    refine ⟨l,c,⟨u,?_⟩,v⟩
    intro b hb
    obtain ⟨r₀,h₀⟩ := qa (p b)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem p hb))
    obtain ⟨_,h₁⟩ := qa (q b)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem q hb))
    refine ⟨(r.trans_lt r₀).trans (half_lt_self b.2.prop),?_⟩
    intro x hx
    let y := jump a x
    let z := b.1.val
    have tt := (G t ht).2.1
    have eq : star t*y*t*z - z*(star t*y*t) =
        star t*(y*(t*z)-(t*z)*y) - z*(star t*(y*t-t*y)) := by
      simp only [mul_sub,← mul_assoc,tt,one_mul]
      abel
    have iso (w) (hw : w ∈ d.G) (v : d.L.V) :
        ‖d.ρ w v‖ = ‖v‖ := by
      refine keep (U := d.ρ w) (e := 1) ?_ v rfl
      rw [← map_star,← map_mul,(G w hw).2.1,map_one]
    rw [j]
    have E : jump (fun _ : Fin 1 => t) y = star t*y*t := by
      simp [jump]
    rw [E]
    unfold Model.err
    rw [eq,map_sub,map_mul d.ρ (star t),map_mul d.ρ z,
      map_mul d.ρ (star t)]
    change ‖d.ρ (star t) (d.ρ (y*(t*z)-t*z*y) d.h) -
      d.ρ z (d.ρ (star t) (d.ρ (y*t-t*y) d.h))‖ < _
    apply (norm_sub_le _ _).trans_lt
    rw [iso _ (G t ht).2.2.2.1,iso _ b.1.prop,
      iso _ (G t ht).2.2.2.1]
    exact (add_lt_add (h₁ x hx) (h₀ x hx)).trans_eq (add_halves _)

def subStates (i : Inc) := {f : i.C → ℂ | Pos f ∧ ‖f 1‖ ≤ 1}

theorem scalarBound {f : i.C → ℂ} (hf : f ∈ subStates i) (x : i.C) :
    ‖f x‖ ≤ ‖x‖ := by
  letI : CompleteSpace i.C := i.cc.completeSpace_coe
  letI : CStarAlgebra i.C := {}
  let L : i.C →L[ℂ] ℂ :=
    { toFun := f
      map_add' := hf.1.2.1
      map_smul' := hf.1.2.2.1
      cont := hf.1.1 }
  have pos (y) : ∃ r : ℝ, 0 ≤ r ∧ L (star y*y) = (r : ℂ) :=
    hf.1.2.2.2 y
  obtain ⟨a,ha,ea⟩ := pos 1
  rw [star_one,one_mul] at ea
  have a1 : a ≤ 1 := by
    have u : ‖L 1‖ ≤ 1 := hf.2
    rwa [ea,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] at u
  have b : ‖L‖ ≤ Real.sqrt ‖L‖ := by
    refine L.opNorm_le_bound (Real.sqrt_nonneg _) ?_
    intro y
    obtain ⟨r,hr,er⟩ := pos y
    have p (z : ℂ) : ∃ t : ℝ, 0 ≤ t ∧
        (r : ℂ) + z*L (star y) +
          (star z*L y + star z*(z*a)) = (t : ℂ) := by
      obtain ⟨t,ht,e⟩ := pos (y + z • (1 : i.C))
      refine ⟨t,ht,?_⟩
      rw [star_add,star_smul,star_one,add_mul,mul_add,mul_add] at e
      simp only [smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
        map_add,map_smul,smul_eq_mul,er,ea] at e
      linear_combination e
    have sym : L (star y) = star (L y) := by
      obtain ⟨_,_,e⟩ := p 1
      obtain ⟨_,_,g⟩ := p Complex.I
      have u := congrArg Complex.im e
      have v := congrArg Complex.im g
      simp [Complex.star_def] at u v
      apply Complex.ext <;> simp [Complex.star_def] <;> linarith
    obtain ⟨t,ht,h⟩ := p (-L y)
    rw [sym] at h
    have e := congrArg Complex.re h
    simp only [Complex.star_def,Complex.add_re,Complex.mul_re,
      Complex.mul_im,Complex.neg_re,Complex.neg_im,
      Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
      Complex.ofReal_im] at e
    have h₂ : ‖L y‖^2 ≤ r := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      nlinarith [mul_nonneg (sub_nonneg.mpr a1) (sq_nonneg (L y).re),
        mul_nonneg (sub_nonneg.mpr a1) (sq_nonneg (L y).im)]
    have l := L.le_opNorm (star y*y)
    rw [er,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,
      CStarRing.norm_star_mul_self] at l
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt (norm_nonneg _)]
    exact h₂.trans (by simpa [sq] using l)
  have t := pow_le_pow_left₀ (norm_nonneg _) b 2
  rw [Real.sq_sqrt (norm_nonneg _)] at t
  exact (L.le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (by nlinarith))

theorem compactScalar (i : Inc) : IsCompact (subStates i) := by
  let S : Set (i.C → ℂ) := {f | ∀ x, ‖f x‖ ≤ ‖x‖}
  have c : IsCompact S := by
    simpa [S,Set.pi,Metric.mem_closedBall] using
      (isCompact_univ_pi (fun x : i.C =>
        isCompact_closedBall (0 : ℂ) ‖x‖))
  let T : Set (i.C → ℂ) := {f |
    (∀ x y, f (x+y) = f x + f y) ∧
    (∀ (z : ℂ) x, f (z • x) = z * f x) ∧
    (∀ x, 0 ≤ (f (star x*x)).re ∧ (f (star x*x)).im = 0) ∧
    ‖f 1‖ ≤ 1}
  have cl : IsClosed T := by
    have ev (x : i.C) : Continuous (fun f : i.C → ℂ => f x) :=
      continuous_apply x
    unfold T
    simp only [Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
      exact isClosed_eq (ev (x+y)) ((ev x).add (ev y))
    · refine isClosed_iInter fun z => isClosed_iInter fun x => ?_
      have cz : Continuous (fun _ : i.C → ℂ => z) := continuous_const
      exact isClosed_eq (ev (z • x)) (cz.mul (ev x))
    · refine isClosed_iInter fun x => ?_
      have cx := ev (star x*x)
      exact IsClosed.inter
        (isClosed_le continuous_const (Complex.continuous_re.comp cx))
        (isClosed_eq (Complex.continuous_im.comp cx) continuous_const)
    · exact isClosed_le (ev 1).norm continuous_const
  have eq : subStates i = S ∩ T := by
    ext f
    constructor
    · intro h
      refine ⟨scalarBound h,h.1.2.1,h.1.2.2.1,?_,h.2⟩
      intro x
      obtain ⟨r,hr,e⟩ := h.1.2.2.2 x
      simp [e,hr]
    · rintro ⟨h,a,b,p,u⟩
      let L : i.C →ₗ[ℂ] ℂ :=
        { toFun := f, map_add' := a, map_smul' := b }
      refine ⟨⟨(L.mkContinuous 1
        (fun x => by rw [one_mul]; exact h x)).continuous,a,b,?_⟩,u⟩
      intro x
      exact ⟨_,(p x).1,Complex.ext rfl (p x).2⟩
  rw [eq]
  exact c.inter_right cl

theorem scalarTopology (i : Inc) : CompactSpace (K i) ∧
    ∀ χ b n, IsClosed (bad i χ b n) := by
  have c := compactScalar i
  have e : states i.C = subStates i ∩ {f | f 1 = 1} := by
    ext f
    exact ⟨fun h => ⟨⟨h.1,by simp [h.2]⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  have k : IsCompact (states i.C) := by
    rw [e]
    exact c.inter_right (isClosed_eq (continuous_apply _) continuous_const)
  letI : CompactSpace (K i) := isCompact_iff_compactSpace.mp k
  letI : CompactSpace ↥(subStates i) := isCompact_iff_compactSpace.mp c
  refine ⟨inferInstance,?_⟩
  intro χ b n
  let F : Set (K i × ↥(subStates i)) :=
    {p | p.1.val - p.2.val ∈ subStates i}
  let G : Set (K i × ↥(subStates i)) := {p | 1 / ((n : ℝ)+1) ≤
    ‖p.2.val (i.j b) - p.2.val 1 * χ b‖}
  have fstV : Continuous (fun p : K i × ↥(subStates i) => p.1.val) :=
    (show Continuous (fun a : K i => a.val) from continuous_subtypeVal).comp
      continuous_fst
  have sndV : Continuous (fun p : K i × ↥(subStates i) => p.2.val) :=
    (show Continuous (fun a : ↥(subStates i) => a.val) from
      continuous_subtypeVal).comp continuous_snd
  have ev (x : i.C) :
      Continuous (fun p : K i × ↥(subStates i) => p.2.val x) :=
    (continuous_apply x).comp sndV
  have cχ : Continuous (fun _ : K i × ↥(subStates i) => χ b) :=
    continuous_const
  have f : IsClosed F := c.isClosed.preimage (fstV.sub sndV)
  have g : IsClosed G := isClosed_le continuous_const
    ((ev (i.j b)).sub ((ev 1).mul cχ)).norm
  have eq : bad i χ b n = Prod.fst '' (F ∩ G) := by
    ext x
    constructor
    · rintro ⟨l,hl,hm,h⟩
      obtain ⟨a,ha,ea⟩ := hl.2.2.2 1
      obtain ⟨z,hz,ez⟩ := hm.2.2.2 1
      rw [star_one,one_mul] at ea ez
      have en := congrArg Complex.re ez
      simp [x.prop.2,ea] at en
      refine ⟨(x,⟨l,hl,?_⟩),⟨⟨hm,?_⟩,h⟩,rfl⟩
      · rw [ea,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
        linarith
      · change ‖(x.val - l) 1‖ ≤ 1
        rw [ez,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]
        linarith
    · rintro ⟨p,⟨u,v⟩,rfl⟩
      exact ⟨_,p.2.prop.1,u.1,v⟩
  rw [eq]
  exact ((f.inter g).isCompact.image continuous_fst).isClosed

def IdentifyR : Prop :=
  ∀ (i : Inc) k, Pair i k → MC k → ∀ s : Site i, s.genuine →
    ∀ d : Model s, d.regular →
    WeightBound (K i) k ∧
    ∃ P : d.Space → K i,
      (∀ x a, (P x).val a = ω d.h (x.f a)) ∧
      ∀ b n, P ⁻¹' bad i d.χ b n = d.event b n

theorem identifyOf (j : IdentifyR) : Identify := by
  intro i k hp mc s hs d hd
  obtain ⟨w,P,e,h⟩ := j i k hp mc s hs d hd
  obtain ⟨c,b⟩ := scalarTopology i
  refine ⟨c,w,P,?_,e,fun y n => ⟨b _ y n,h y n⟩⟩
  have ev : Continuous (fun x : d.Space =>
      fun (a : i.C) (v w : d.L.V) =>
        inner ℂ v (x.f a w)) := continuous_induced_dom
  have ct : Continuous (fun x : d.Space => (P x).val) := by
    apply continuous_pi
    intro a
    simp only [e,ω]
    exact (continuous_apply d.h).comp
      ((continuous_apply d.h).comp ((continuous_apply a).comp ev))
  exact ct.subtype_mk (fun x => (P x).property)

theorem theorem83R
    (red : Red) (pur : Purity) (c : Compact22) (a : Columns25)
    (u : Polar29) (l : BuildLaw) (j : IdentifyR)
    (univRep : Universal) (st : Stabilize) (inv : InvariantR)
    (sf : SemifiniteR) (iii : IIIoneR) (exh : ExhaustR)
    (amp : Amplify) (g : Glue) (hfix : Fixing)
    {A : Type} [CStarAlgebra A] (B : StarSubalgebra ℂ A)
    (cb : IsClosed (B : Set A)) (sep : Separates (B : Set A))
    {k m : Card0} (hd : DenseBound B k) (hk : ℵ₀ ≤ k)
    (lt : k < m) (hm : RadonLower m) : B = ⊤ :=
  theorem83L8 red pur c a rulesProof u l (identifyOf j)
    univRep st inv sf iii exh amp g hfix B cb sep hd hk lt hm

end Kaplansky.R151
