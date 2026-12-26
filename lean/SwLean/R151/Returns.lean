module

public import SwLean.R151.Elementary

/-! # Ordered returns for finite tests -/

@[expose] public section

open Set

namespace Kaplansky.R151

structure Tail (K : Type) [TopologicalSpace K] where
  Test : Type
  A : Finset Test → Set (K → K)
  mono : Antitone A
  ne : ∀ i, (A i).Nonempty
  cont : ∀ i f, f ∈ A i → Continuous f

namespace Tail

variable {K : Type} [TopologicalSpace K]

def limits (a : Tail K) := ⋂ i, closure (a.A i)

def Returns (a : Tail K) (x : K) :=
  ∀ i, x ∈ closure ((fun f : K → K => f x) '' a.A i)

def Rule (a b c : Tail K) : Prop :=
  ∀ k, ∃ i, ∀ f ∈ a.A i, ∃ j, ∀ g ∈ b.A j, f ∘ g ∈ c.A k

theorem product {a b c : Tail K} (h : Rule a b c)
    {f g} (hf : f ∈ a.limits) (hg : g ∈ b.limits) :
    f ∘ g ∈ c.limits := by
  apply mem_iInter.mpr
  intro k
  obtain ⟨i,hi⟩ := h k
  have hc : IsClosed (closure (c.A k)) := isClosed_closure
  have r : Continuous (fun u : K → K => u ∘ g) :=
    continuous_pi fun x => continuous_apply (g x)
  refine closure_minimal ?_ (hc.preimage r) (mem_iInter.mp hf i)
  intro u hu
  obtain ⟨j,hj⟩ := hi u hu
  have l : Continuous (fun v : K → K => u ∘ v) :=
    continuous_pi fun x => (a.cont i u hu).comp (continuous_apply x)
  refine closure_minimal ?_ (hc.preimage l) (mem_iInter.mp hg j)
  intro v hv
  change u ∘ v ∈ closure (c.A k)
  exact subset_closure (hj v hv)

theorem fixed {a : Tail K} {f x} (hf : f ∈ a.limits) (h : f x = x) :
    a.Returns x := by
  intro i
  let E := fun v : K → K => v x
  have hv : Continuous E := continuous_apply x
  have hc : IsClosed (closure (E '' a.A i)) := isClosed_closure
  have e : f x ∈ closure (E '' a.A i) := by
    refine closure_minimal ?_ (hc.preimage hv) (mem_iInter.mp hf i)
    intro v h'
    change E v ∈ closure (E '' a.A i)
    apply subset_closure
    exact ⟨v,h',rfl⟩
  rw [h] at e
  exact e

variable [CompactSpace K] [T2Space K]

theorem exists_limit (a : Tail K) : a.limits.Nonempty := by
  classical
  let U := fun i => (closure (a.A i))ᶜ
  by_contra bad
  have cover : univ ⊆ ⋃ i, U i := by
    intro f _
    by_contra hf
    apply bad
    refine ⟨f,mem_iInter.mpr fun i => ?_⟩
    by_contra hn
    exact hf (mem_iUnion.mpr ⟨i,hn⟩)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun _ => isClosed_closure.isOpen_compl) cover
  obtain ⟨f,hf⟩ := a.ne (s.biUnion id)
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs (mem_univ f))
  obtain ⟨his,hno⟩ := mem_iUnion.mp hi
  have sub : i ⊆ s.biUnion id :=
    fun x hx => Finset.mem_biUnion.mpr ⟨i,his,hx⟩
  exact hno (subset_closure (a.mono sub hf))

theorem common (a b : Tail K) (aa : Rule a a a) (bb : Rule b b b)
    (ab : Rule a b a) (ba : Rule b a a) (x : K) :
    ∃ y, a.Returns y ∧ b.Returns y := by
  let _ : Semigroup (K → K) := {
    mul := fun f g => f ∘ g
    mul_assoc := fun _ _ _ => rfl }
  have r (g : K → K) : Continuous fun f : K → K => f * g := by
    change Continuous (fun f : K → K => f ∘ g)
    exact continuous_pi fun x => continuous_apply (g x)
  have cp (t : Tail K) : IsCompact t.limits :=
    (isClosed_iInter fun i =>
      (isClosed_closure : IsClosed (closure (t.A i)))).isCompact
  have mult {d e t : Tail K} (h : Rule d e t) :
      ∀ ⦃u v⦄, u ∈ d.limits → v ∈ e.limits → u * v ∈ t.limits := by
    intro u v hu hv
    exact product h hu hv
  obtain ⟨y,⟨q,hq,eq⟩,⟨p,hp,ep⟩⟩ :=
    common_returns r a.limits b.limits a.exists_limit b.exists_limit
      (cp a) (cp b) (mult aa) (mult bb) (mult ab) (mult ba)
      (fun f z => f z) (fun _ _ _ => rfl) x
  exact ⟨y,fixed hp ep,fixed hq eq⟩

end Tail

end Kaplansky.R151
