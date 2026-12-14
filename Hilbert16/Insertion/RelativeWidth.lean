module

public import Hilbert16.Insertion.ShiftRoot

@[expose] public section

/-! Relative control of a width when either scaled displacement is bounded. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {a : Exponent (D.n+1)} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
  {ι : Type*} {l : Filter ι} {p : ι → B.X × A.E} {w : ι → ℝ} {v : ℝ}

def baseWidth (G : StateGraph D B) (a : Exponent (D.n+1)) := G.W.monomial a ∘ StateGraph.embed C
def movedWidth (G : StateGraph D B) (a : Exponent (D.n+1)) := G.W.monomial a ∘ realize C

variable (hg : G.Tame) (hf : BoundedSlope B.ranges (pivot C)) (ha : 0 < a)
  (hp : Tendsto p l A.rest.ranges) (hw : Tendsto w l (𝓝 0))
include hg hf ha hp hw

theorem width_error {r : ι → ℝ} (h : Tendsto (fun i => w i / r i) l (𝓝 v)) :
    Tendsto (fun i => (movedWidth C G a (p i,w i) - baseWidth C G a (p i)) / r i) l (𝓝 0) := by
  have he := ((offset C hf hg ha).comp (hp.prodMk hw)).mul h
  rw [zero_mul] at he
  refine he.congr' (Eventually.of_forall fun i => ?_)
  change (movedWidth C G a (p i,w i) - baseWidth C G a (p i)) / w i * (w i / r i) =
    (movedWidth C G a (p i,w i) - baseWidth C G a (p i)) / r i
  by_cases h₀ : w i = 0
  · rw [h₀,show movedWidth C G a (p i,0) = baseWidth C G a (p i) from rfl,sub_self,zero_div,zero_mul,zero_div]
  exact div_mul_div_cancel₀ h₀

theorem relative_base (h : Tendsto (fun i => w i / baseWidth C G a (p i)) l (𝓝 v)) :
    Tendsto (fun i => movedWidth C G a (p i,w i) / baseWidth C G a (p i)) l (𝓝 1) := by
  have he := (width_error C hg hf ha hp hw h).add_const 1
  rw [zero_add] at he
  refine he.congr' (Eventually.of_forall fun i => ?_)
  have hn : baseWidth C G a (p i) ≠ 0 := (G.W.pos _ _).ne'
  rw [sub_div,div_self hn,sub_add_cancel]

theorem relative_moved (h : Tendsto (fun i => w i / movedWidth C G a (p i,w i)) l (𝓝 v)) :
    Tendsto (fun i => movedWidth C G a (p i,w i) / baseWidth C G a (p i)) l (𝓝 1) := by
  have he := (width_error C hg hf ha hp hw h).const_sub 1
  rw [sub_zero] at he
  have ht := he.inv₀ one_ne_zero
  rw [inv_one] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  have hn : movedWidth C G a (p i,w i) ≠ 0 := (G.W.pos _ _).ne'
  rw [sub_div,div_self hn,sub_sub_cancel,inv_div]

end Hilbert16.Insertion
