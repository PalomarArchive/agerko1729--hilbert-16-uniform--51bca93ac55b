module

public import Hilbert16.Flags.TwinOperations

@[expose] public section

/-! Approximating a moving smooth germ to finite order and a
specified exponential accuracy. The approximant is holomorphic
and has exactly the same value at the base point. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit

variable {ι X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} (hu : Tendsto U l atTop) {a : ℝ} {n k : ℕ}
    {x : ι → X} {g : ι → Y → E} {f : ι → X → Y}

open Reexpansion (read derivative Near Agrees)
open Implicit.Indexed (Budget)
variable {D : Budget l} {q : ι → X → Y}

open Reexpansion (compose)
variable [NormedSpace ℂ X] [NormedSpace ℂ Y] [NormedSpace ℂ E]

def Proxy (D : Budget l) (n : ℕ) (x : ι → X) (f : ι → X → Y) : Prop :=
  ∃ q, read q x = read f x ∧ (∀ᶠ i in l,AnalyticAt ℂ (q i) (x i)) ∧ Twin D n x f q

namespace Proxy

theorem live (h : Proxy D n x f) : Orders l D.U 0 n x f := by
  obtain ⟨_,_,_,h⟩ := h
  exact h.live

theorem of_twin (h : Twin D n x f q) (ha : ∀ᶠ i in l,AnalyticAt ℂ (q i) (x i))
    (he : read q x =ᶠ[l] read f x) : Proxy D n x f := by
  classical
  let t := fun i => if q i (x i) = f i (x i) then q i else f i
  have eqn : q =ᶠ[l] t := he.mono fun i hi => (ite_eq_left hi).symm
  have agree : Agrees l x q t := eqn.mono fun _ h => by rw [h]
  refine ⟨t,funext fun i => ?_,(ha.and eqn).mono fun _ h => h.2 ▸ h.1,
    h.live,h.frozen.congr agree,h.gap.congr (agree.mono fun _ h => EventuallyEq.rfl.sub h)⟩
  change t i (x i) = f i (x i)
  unfold t
  split <;> simp_all only

theorem hol (h : Orders l D.U 0 n x f) (ha : ∀ᶠ i in l,AnalyticAt ℂ (f i) (x i)) :
    Proxy D n x f := by
  refine ⟨f,rfl,ha,h,h,?_⟩
  rw [sub_self]
  exact Orders.const (.zero (.of_forall fun _ => rfl))

theorem comp (hg : Proxy D n (read f x) g) (hf : Proxy D n x f) :
    Proxy D n x (compose g f) := by
  obtain ⟨r,hr,hra,hg⟩ := hg
  obtain ⟨q,hq,hqa,hf⟩ := hf
  refine ⟨compose r q,?_,?_,hg.comp hf hq⟩
  · change read r (read q x) = read g (read f x)
    rw [hq,hr]
  filter_upwards [hra,hqa] with i hi hk
  exact hi.comp_of_eq hk (congrFun hq i)

theorem congr (h : Proxy D n x f) (he : Agrees l x f q) : Proxy D n x q := by
  obtain ⟨r,hr,ha,hv⟩ := h
  refine of_twin ⟨hv.live.congr he,hv.frozen,hv.gap.congr (he.mono fun _ hh => hh.sub .rfl)⟩ ha ?_
  rw [hr]
  exact he.mono fun _ h => h.eq_of_nhds

end Proxy


end Hilbert16.Flags.Response
