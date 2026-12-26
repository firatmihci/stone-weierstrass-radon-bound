module

public import SwLean.R151.Framework

@[expose] public section
noncomputable section

open Set
open scoped Cardinal

namespace Kaplansky.R151

variable {H : Hilb} {i : Inc}

/-- Projection onto the closed orbit of a unital star algebra. -/
theorem orbit (S : Set (Op H)) (v : H.V) (o : (1 : Op H) ∈ S)
    (a : ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S)
    (c : ∀ (z : ℂ) x, x ∈ S → z • x ∈ S)
    (m : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S)
    (s : ∀ x ∈ S, star x ∈ S) :
    ∃ e ∈ comm S, star e = e ∧ e*e = e ∧ e v = v ∧
      ∀ w, e w ∈ closure ((fun x : Op H => x v) '' S) := by
  let V : Submodule ℂ H.V :=
    { carrier := (fun x : Op H => x v) '' S
      zero_mem' := ⟨0,by simpa using c 0 1 o,rfl⟩
      add_mem' := by
        rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
        exact ⟨_,a x hx y hy,rfl⟩
      smul_mem' := by
        rintro z _ ⟨x,hx,rfl⟩
        exact ⟨_,c z x hx,rfl⟩ }
  let W := V.topologicalClosure
  have cl : IsClosed (W : Set H.V) := by
    change IsClosed (closure (V : Set H.V))
    exact isClosed_closure
  letI : CompleteSpace W := cl.completeSpace_coe
  let J : W →L[ℂ] H.V := W.subtypeL
  let e : Op H := J.comp J.adjoint
  have rightExt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      {x y : E} (h : ∀ z : E, inner ℂ x z = inner ℂ y z) : x = y := by
    have t : inner ℂ (x - y) (x - y) = 0 := by
      rw [inner_sub_left,h,sub_self]
    simpa [inner_self_eq_norm_sq_to_K,sub_eq_zero] using t
  have mem (w : H.V) : e w ∈ W := (J.adjoint w).property
  have fix (w : H.V) (hw : w ∈ W) : e w = w := by
    have t : J.adjoint w = (⟨w,hw⟩ : W) := by
      apply rightExt
      intro z
      change inner ℂ (J.adjoint w) z = inner ℂ w (J z)
      rw [ContinuousLinearMap.adjoint_inner_left]
    exact congrArg (fun z : W => J z) t
  have es : star e = e := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro w
    apply rightExt
    intro z
    rw [ContinuousLinearMap.adjoint_inner_left]
    change inner ℂ w (J (J.adjoint z)) = inner ℂ (J (J.adjoint w)) z
    calc
      inner ℂ w (J (J.adjoint z)) =
          inner ℂ (J.adjoint w) (J.adjoint z) := by
        rw [ContinuousLinearMap.adjoint_inner_left]
      _ = inner ℂ (J (J.adjoint w)) z := by
        rw [ContinuousLinearMap.adjoint_inner_right]
  have aux (y) (hy : y ∈ S) : e*y*e = y*e := by
    have p : MapsTo y (V : Set H.V) V := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,m y hy x hx,rfl⟩
    exact ContinuousLinearMap.ext fun w =>
      fix _ (p.closure y.continuous (mem w))
  have hv : v ∈ V := ⟨1,o,rfl⟩
  have hw : v ∈ W := by
    change v ∈ closure (V : Set H.V)
    exact subset_closure hv
  refine ⟨e,?_,es,ContinuousLinearMap.ext (fun w => fix _ (mem w)),
    fix _ hw,mem⟩
  intro y hy
  have t := congrArg star (aux _ (s y hy))
  simp only [star_mul,star_star,es,← mul_assoc,aux y hy] at t
  exact t.symm

def Rep.b (p : Rep i) : i.B →⋆ₐ[ℂ] Op p.H :=
  p.π.comp
    { toFun := i.j
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      commutes' := fun _ => rfl
      map_star' := fun _ => rfl }

/-- Support of a vector, with the orbit description retained. -/
theorem suppAt (p : Rep i) (v : p.H.V) :
    ∃ q ∈ p.M, star q = q ∧ q*q = q ∧ q v = v ∧
      (∀ w, q w ∈ closure ((fun x : Op p.H => x v) '' comm (range p.b))) ∧
      ∀ x ∈ p.M, ∀ y ∈ p.M, x v = y v → x*q = y*q := by
  let S := comm (range p.b)
  have sc : ∀ x ∈ S, star x ∈ S := by
    rintro y hy _ ⟨b,rfl⟩
    have t : y*p.b (star b) = p.b (star b)*y :=
      hy _ ⟨star b,rfl⟩
    rw [map_star] at t
    simpa only [star_mul,star_star] using (congrArg star t).symm
  obtain ⟨q,hq,qs,qq,qv,mem⟩ := orbit S v
    (by intro x _; rw [one_mul,mul_one])
    (by intro x a y b z h; rw [add_mul,mul_add,a _ h,b _ h])
    (by intro c x a z h; rw [smul_mul_assoc,mul_smul_comm,a _ h])
    (by intro x a y b z h
        rw [mul_assoc,b _ h,← mul_assoc,a _ h,mul_assoc]) sc
  refine ⟨q,hq,qs,qq,qv,mem,?_⟩
  intro x hx y hy eq
  apply ContinuousLinearMap.ext
  intro u
  refine closure_minimal ?_ (isClosed_eq x.continuous y.continuous) (mem u)
  rintro _ ⟨z,hz,rfl⟩
  change (x*z) v = (y*z) v
  rw [hx z hz,hy z hz,mul_apply_eq_comp,mul_apply_eq_comp,eq]

theorem unitOf (r : Op H) (hne : r ≠ 0) (rr : r*r = r) :
    ∃ v : H.V, r v = v ∧ ‖v‖ = 1 := by
  obtain ⟨w,hw⟩ : ∃ w, r w ≠ 0 := by
    by_contra! z
    exact hne (ContinuousLinearMap.ext z)
  refine ⟨(‖r w‖ : ℂ)⁻¹ • r w,?_,?_⟩
  · rw [map_smul]
    change (‖r w‖ : ℂ)⁻¹ • (r*r) w = _
    rw [rr]
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

theorem supportProof : Support := by
  intro i p r h
  obtain ⟨⟨hr,hc⟩,hne,_,rr⟩ := h.1.1
  obtain ⟨v,rv,nv⟩ := unitOf r hne rr
  obtain ⟨e,he,es,ee,ev,_,lift⟩ := suppAt p v
  have re := (lift r hr e he (rv.trans ev.symm)).trans ee
  refine ⟨e,⟨⟨he,by rw [re,← hc e he,re]⟩,?_,es,ee⟩,v,⟨ev,nv⟩,?_⟩
  · intro z
    rw [z] at ev
    exact one_ne_zero (nv.symm.trans (norm_eq_zero.mpr ev.symm))
  · rintro x ⟨hx,ex⟩ z
    have xe := lift x hx 0 (by intro t _; simp) z
    rw [← ex,mul_assoc,xe,zero_mul,mul_zero]

/-- A positive functional dominated on squares by a multiple
of an extreme state is proportional to it. -/
theorem proportional {X : Type} [Ring X] [Star X] [SMul ℂ X]
    [TopologicalSpace X] {f g : X → ℂ}
    (h : f ∈ extremePoints ℝ (states X)) (hg : Pos g)
    (a k : ℝ) (ha : 0 ≤ a) (hk : 0 ≤ k) (hu : g 1 = (a : ℂ))
    (hb : ∀ x, ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ s ≤ k*r ∧
      f (star x*x) = (r : ℂ) ∧ g (star x*x) = (s : ℂ))
    (x : X) : g x = (a : ℂ)*f x := by
  have hf : f ∈ states X := h.1
  let C := k+a+1
  have hc : 0 < C := by dsimp [C]; positivity
  have hn : (C : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  let F := fun (t : ℝ) y => f y + (t : ℂ)*(g y-a*f y)/C
  have u (t : ℝ) (ht : t = 1 ∨ t = -1) : F t ∈ states X := by
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
    · exact hf.1.1.add ((continuous_const.mul
        (hg.1.sub (continuous_const.mul hf.1.1))).div_const _)
    · intro y z
      dsimp [F]
      rw [hf.1.2.1,hg.2.1]
      ring
    · intro z y
      dsimp [F]
      rw [hf.1.2.2.1,hg.2.2.1]
      ring
    · intro y
      obtain ⟨r,s,hr,hs,le,er,es⟩ := hb y
      refine ⟨r+t*(s-a*r)/C,?_,?_⟩
      · suffices -r ≤ t*(s-a*r)/C by linarith
        apply (le_div_iff₀ hc).2
        dsimp [C]
        rcases ht with rfl | rfl <;>
          nlinarith [mul_nonneg ha hr,mul_nonneg hk hr]
      · simp [F,er,es]
    · simp [F,hf.2,hu]
  have seg : f ∈ openSegment ℝ (F 1) (F (-1)) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext y
    simp only [Pi.add_apply,Pi.smul_apply,Complex.real_smul,F]
    push_cast
    ring
  have E := h.2 (u 1 (.inl rfl)) (u (-1) (.inr rfl)) seg
  have e := congrFun E x
  simp only [F,Complex.ofReal_one,Complex.ofReal_neg] at e
  field_simp [hn] at e
  first
  | linear_combination e
  | linear_combination -e
  | linear_combination e / 2

theorem ωsq (v : H.V) (x : Op H) :
    ω v (star x*x) = ((‖x v‖^2 : ℝ) : ℂ) := by
  simp [ω,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]

def vf (p : Rep i) (v : p.H.V) (b : i.B) := ω v (p.b b)

theorem vf_sq (p : Rep i) (v : p.H.V) (b : i.B) :
    vf p v (star b*b) = ((‖p.b b v‖^2 : ℝ) : ℂ) := by
  unfold vf
  rw [map_mul,map_star,ωsq]

theorem vf_one (p : Rep i) (v : p.H.V) :
    vf p v 1 = ((‖v‖^2 : ℝ) : ℂ) := by
  have h := vf_sq p v 1
  rw [star_one,one_mul,map_one] at h
  exact h

theorem vf_pos (p : Rep i) (v : p.H.V) : Pos (vf p v) := by
  refine ⟨?_,?_,?_,fun b => ⟨_,sq_nonneg _,vf_sq p v b⟩⟩
  · letI : CompleteSpace i.B := i.cb.completeSpace_coe
    letI : CStarAlgebra i.B := {}
    have ct : Continuous p.b := by
      first
      | exact map_continuous p.b
      | exact NonUnitalStarAlgHomClass.continuous p.b
      | exact StarAlgHomClass.continuous p.b
      | refine (p.b.toAlgHom.toLinearMap.mkContinuous 1 ?_).continuous
        intro b
        rw [one_mul]
        change ‖p.b b‖ ≤ ‖b‖
        first
        | exact NonUnitalStarAlgHomClass.norm_apply_le p.b b
        | exact NonUnitalStarAlgHom.norm_apply_le p.b b
    unfold vf ω
    exact continuous_const.inner (ct.clm_apply continuous_const)
  · intro a b
    unfold vf ω
    rw [map_add]
    change inner ℂ v (p.b a v + p.b b v) = _
    rw [inner_add_right]
  · intro z b
    unfold vf ω
    rw [map_smul]
    change inner ℂ v (z • p.b b v) = _
    rw [inner_smul_right]

/-- Purity forces a squared-norm identity on the entire
closed commutant orbit. -/
theorem pureOrbit (p : Rep i) (v : p.H.V)
    (pure : vf p v ∈ extremePoints ℝ (states i.B))
    (x : Op p.H) (hx : x ∈ p.M) (w : p.H.V)
    (hw : w ∈ closure ((fun t : Op p.H => t v) '' comm (range p.b))) :
    ‖x w‖^2 = ‖w‖^2 * ‖x v‖^2 := by
  obtain ⟨q,hq,_,_,qv,mem⟩ := orbit (range p.b) v
    ⟨1,map_one p.b⟩
    (by rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩; exact ⟨_,map_add p.b a b⟩)
    (by rintro z _ ⟨b,rfl⟩; exact ⟨_,map_smul p.b z b⟩)
    (by rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩; exact ⟨_,map_mul p.b a b⟩)
    (by rintro _ ⟨b,rfl⟩; exact ⟨_,map_star p.b b⟩)
  have xv : x v ∈ closure ((fun t : Op p.H => t v) '' range p.b) := by
    have e : q (x v) = x v := by
      change (q*x) v = x v
      rw [← hx q hq,mul_apply_eq_comp,qv]
    simpa only [e] using mem (x v)
  have cl : IsClosed {u : p.H.V | ‖x u‖^2 = ‖u‖^2 * ‖x v‖^2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ cl hw
  rintro _ ⟨t,ht,rfl⟩
  change ‖(x*t) v‖^2 = ‖t v‖^2 * ‖x v‖^2
  rw [hx t ht,mul_apply_eq_comp]
  have cl' : IsClosed {u : p.H.V | ‖t u‖^2 = ‖t v‖^2 * ‖u‖^2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ cl' xv
  rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
  have c (a : i.B) : t (p.b a v) = p.b a (t v) :=
    congrArg (fun f : Op p.H => f v) (ht _ ⟨a,rfl⟩)
  have bounds (a : i.B) :
      ‖p.b a (t v)‖^2 ≤ ‖t‖^2 * ‖p.b a v‖^2 := by
    rw [← c a,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (t.le_opNorm _) 2
  have e := proportional pure (vf_pos p (t v)) (‖t v‖^2) (‖t‖^2)
    (sq_nonneg _) (sq_nonneg _) (vf_one p _) (fun a =>
      ⟨_,_,sq_nonneg _,sq_nonneg _,bounds a,
        vf_sq p v a,vf_sq p (t v) a⟩) (star b*b)
  rw [vf_sq,vf_sq,← c b,← Complex.ofReal_mul] at e
  exact Complex.ofReal_injective e

theorem splitProof : Split214 := by
  intro i _ _ _ s hs d hd
  obtain ⟨⟨he,_,es,ee⟩,_,sub,_,sd,_,_,_,⟨a,ha,b,hb,aa,bb,ab⟩,_⟩ := hs
  obtain ⟨_,oe,alg,normals,nh,_,sep,_⟩ := hd
  obtain ⟨z,hz⟩ := normals d.h
  let v := s.e z
  have ev : s.e v = v := congrArg (fun x : Op s.p.H => x z) ee
  have cutω (x : Op s.p.H) : ω z (s.e*x*s.e) = ω v x := by
    change inner ℂ z (s.e (x v)) = inner ℂ (s.e z) (x v)
    have adj : s.e.adjoint = s.e := by
      rw [← ContinuousLinearMap.star_eq_adjoint,es]
    rw [← ContinuousLinearMap.adjoint_inner_left,adj]
  have eq : d.χ = vf s.p v := by
    funext y
    have hy : s.p.b y ∈ s.p.M :=
      fun t ht => (ht _ ⟨y,rfl⟩).symm
    have hy' : s.e*s.p.b y*s.e ∈ s.M := by
      refine ⟨?_,?_⟩
      · intro t ht
        rw [mul_assoc,he t ht,← mul_assoc,mul_assoc s.e (s.p.b y) t,
          hy t ht,← mul_assoc,he t ht]
        simp only [mul_assoc]
      · simp only [← mul_assoc,ee]
        simp only [mul_assoc,ee]
    exact (hz _ hy').trans (cutω _)
  have hv : vf s.p v 1 = 1 := by
    rw [← eq]
    change ω d.h (d.σ (s.e*s.p.π 1*s.e)) = 1
    rw [map_one,mul_one,ee,oe]
    simp [ω,inner_self_eq_norm_sq_to_K,nh]
  rw [eq]
  refine ⟨⟨vf_pos _ _,hv⟩,?_⟩
  intro pure
  obtain ⟨q,hq,qs,qq,qv,mem,lift⟩ := suppAt s.p v
  have eq' := (lift s.e he q hq (ev.trans qv.symm)).trans qq
  have qe : q*s.e = q := by
    simpa only [star_mul,es,qs] using congrArg star eq'
  let y := s.e - q
  have hy : y ∈ s.M := by
    refine ⟨?_,?_⟩
    · intro t ht
      simp only [y,sub_mul,mul_sub,he t ht,hq t ht]
    · simp only [y,mul_sub,sub_mul,ee,eq',qe]
  have sy : star y = y := by simp only [y,star_sub,es,qs]
  have yy : y*y = y := by
    simp [y,sub_mul,mul_sub,ee,eq',qe,qq]
  have ss : star (d.σ y)*d.σ y = d.σ y := by
    rw [← (alg y hy).1,sy,← ((alg y hy).2.2 y hy).2,yy]
  have yv : y v = 0 := by
    change s.e v - q v = 0
    rw [ev,qv,sub_self]
  have z0 : ω d.h (star (d.σ y)*d.σ y) = 0 := by
    rw [ss,hz y hy,← hy.2,cutω]
    simp [ω,yv]
  rw [ωsq] at z0
  have e : s.e = q := sub_eq_zero.mp (sep y hy (by simpa using z0))
  have fix (x) (hx : x ∈ s.D) : q (x v) = x v := by
    rw [← e]
    have t := congrArg (fun u : Op s.p.H => u v) (sub hx).2
    simpa only [mul_apply_eq_comp,ev] using t
  have h := pureOrbit s.p v pure (star a) (sub (sd _ ha)).1 (b v)
    (by simpa only [fix b hb] using mem (b v))
  have bv : b v ≠ 0 := by
    intro z'
    have t : v = 0 := calc
      v = (star b*b) v := by rw [bb,ev]
      _ = 0 := by rw [mul_apply_eq_comp,z',map_zero]
    simp [vf_one,t] at hv
  have av := pureOrbit s.p v pure (star a) (sub (sd _ ha)).1 (a v)
    (by simpa only [fix a ha] using mem (a v))
  have az : star a (b v) = 0 :=
    congrArg (fun x : Op s.p.H => x v) ab
  have ax : star a (a v) = v := by
    change (star a*a) v = v
    rw [aa,ev]
  rw [az,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
  have bad := (mul_eq_zero.mp h.symm).resolve_left
    (pow_ne_zero _ (norm_ne_zero_iff.mpr bv))
  rw [ax,bad,mul_zero] at av
  rw [vf_one,av] at hv
  norm_num at hv

/-- Finite Gram factorization by successive orthogonalization.
The zero first-vector case requires no division hypothesis. -/
theorem gramFactor {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (n : ℕ) (u : Fin n → E) :
    ∃ B : Fin n → Fin n → ℂ, ∀ j l,
      inner ℂ (u j) (u l) = ∑ k, star (B k j) * B k l := by
  induction n with
  | zero => exact ⟨0,fun j => Fin.elim0 j⟩
  | succ n ih =>
    let e := (‖u 0‖ : ℂ)⁻¹ • u 0
    let c (j) := inner ℂ e (u j)
    let r (j) := u j - c j • e
    have h : r 0 = 0 ∧ ∀ j, inner ℂ e (r j) = 0 := by
      by_cases z : u 0 = 0
      · simp [r,c,e,z]
      have ne : ‖e‖ = 1 := by
        unfold e
        rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr z)]
      have a : inner ℂ e e = 1 := by
        simp [inner_self_eq_norm_sq_to_K,ne]
      have b : (‖u 0‖ : ℂ) • e = u 0 := by
        simp [e,smul_smul,z]
      have d : c 0 = (‖u 0‖ : ℂ) := by
        change inner ℂ e (u 0) = _
        conv_lhs => rhs; rw [← b]
        rw [inner_smul_right,a,mul_one]
      refine ⟨by simp [r,d,b],?_⟩
      intro j
      change inner ℂ e (u j - c j • e) = 0
      rw [inner_sub_right,inner_smul_right,a,mul_one]
      exact sub_self (c j)
    obtain ⟨B,hB⟩ := ih (fun j => r j.succ)
    let y : Fin n → Fin (n+1) → ℂ := fun k => Fin.cons 0 (B k)
    refine ⟨Fin.cons c y,?_⟩
    intro j l
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    have t : inner ℂ (r j) (r l) = ∑ k, star (y k j) * y k l := by
      cases j using Fin.cases <;> cases l using Fin.cases <;>
        simp [y,h.1,hB]
    rw [← t]
    have a : inner ℂ (r j) e = 0 := by
      rw [← inner_conj_symm,h.2,map_zero]
    change _ = _ + inner ℂ (r j) (u l - c l • e)
    rw [inner_sub_right,inner_smul_right,a,mul_zero,sub_zero]
    simp only [r,inner_sub_left,inner_smul_left,Complex.star_def,c]
    ring

/-- A minimal projection gives a scalar CP retraction.
Amplify handles the passage back to the central projection. -/
theorem atomicOf (amp : Amplify) : Atomic := by
  rintro i p r h ⟨e,he,hm⟩
  apply amp i p r h e he
  obtain ⟨v,ev,nv⟩ := unitOf e he.2.1 he.2.2.2
  let g : Op p.H →ₗ[ℂ] ℂ :=
    { toFun := ω v
      map_add' := by intros; simp [ω,inner_add_right]
      map_smul' := by intros; simp [ω,inner_smul_right] }
  have ge : g e = 1 := by
    change inner ℂ v (e v) = 1
    simp [ev,inner_self_eq_norm_sq_to_K,nv]
  have ee := he.2.2.2
  refine ⟨fun x => g x • e,⟨?_,?_,?_,?_⟩,?_⟩
  · intro x _
    refine ⟨?_,by rw [mul_smul_comm,smul_mul_assoc,ee,ee]⟩
    intro t ht
    rw [smul_mul_assoc,mul_smul_comm,he.1.1 t ht]
  · intro x _ y _
    change g (x+y) • e = g x • e + g y • e
    rw [map_add,add_smul]
  · intro z x _
    simp only [map_smul,smul_eq_mul,smul_smul]
  · intro n a _
    let u (j : Fin n) : PiLp 2 (fun _ : Fin n => p.H.V) :=
      WithLp.toLp 2 (fun k => a k j v)
    obtain ⟨B,hB⟩ := gramFactor n u
    refine ⟨fun k j => B k j • e,?_⟩
    intro j l
    have t := hB j l
    change ∑ k, inner ℂ (a k j v) (a k l v) = _ at t
    have f (x y : Op p.H) : g (star x*y) = inner ℂ (x v) (y v) := by
      change inner ℂ v (star x (y v)) = _
      rw [ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    simp only [map_sum,f]
    rw [t,Finset.sum_smul]
    refine Finset.sum_congr rfl ?_
    intro k _
    change (star (B k j) * B k l) • e = star (B k j • e) * (B k l • e)
    rw [star_smul,he.2.2.1,smul_mul_assoc,mul_smul_comm,ee,smul_smul]
  · rintro x ⟨hx,ex⟩
    have re : r*e = e := calc
      r*e = r*(r*e*r) := congrArg (r * ·) he.1.2.symm
      _ = e := by rw [← mul_assoc,← mul_assoc,h.1.1.2.2.2,he.1.2]
    have er := (h.1.1.1.2 e he.1.1).symm.trans re
    have rx : r*x*r = x := by
      rw [← ex,← mul_assoc,← mul_assoc,re,mul_assoc _ e r,er]
    obtain ⟨z,eq⟩ := hm x ⟨⟨hx,rx⟩,ex⟩
    change g x • e = x
    rw [eq,map_smul,ge,smul_eq_mul,mul_one]

theorem theorem83L8
    (red : Red) (pur : Purity) (c : Compact22) (a : Columns25)
    (r : Rules26) (u : Polar29) (l : BuildLaw) (j : Identify)
    (univRep : Universal) (st : Stabilize) (inv : InvariantR)
    (sf : SemifiniteR) (iii : IIIoneR) (exh : ExhaustR)
    (amp : Amplify) (g : Glue) (hfix : Fixing)
    {A : Type} [CStarAlgebra A] (B : StarSubalgebra ℂ A)
    (cb : IsClosed (B : Set A)) (sep : Separates (B : Set A))
    {k m : Card0} (hd : DenseBound B k) (hk : ℵ₀ ≤ k)
    (lt : k < m) (hm : RadonLower m) : B = ⊤ :=
  theorem83 red pur c a r u (lawOf l j) splitProof univRep supportProof
    (cornersR st inv sf iii exh) amp (atomicOf amp) g hfix B cb sep hd hk lt hm

end Kaplansky.R151
