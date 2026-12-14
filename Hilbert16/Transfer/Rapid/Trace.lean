module

public import Hilbert16.Transfer.Residue.Model

@[expose] public section

/-! In a rapidly damped scalar equation each layer charge is
a positive integral multiple of the common slow unit. The
states along a word count powers of the fast exponential.
Their slow charges are sums of two natural numbers, one
decreasing and the other increasing. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
namespace Rapid
variable {L : Letters I} {ω : ℝ} {j i m n : ℕ}

def label (ω : ℝ) (i j : ℕ) : Charge := (ω*j,i)

structure Layers (L : Letters I) (ω : ℝ) where
  pos : 0 < ω
  left : I → ℕ
  right : I → ℕ
  damp : L.damp = (0,1)
  first : ∀ i, L.left i = label ω 0 (left i)
  second : ∀ i, L.right i = label ω 0 (right i)
  step : ∀ i, 0 < left i + right i

structure State where
  left : ℕ
  right : ℕ
  degree : ℕ

namespace State
def slow (s : State) := s.left + s.right
def charge (ω : ℝ) (s : State) := label ω s.degree s.slow
def key (s : State) := (s.right:ℤ)-s.left
def Ahead (s t : State) := t.left ≤ s.left ∧ s.right ≤ t.right ∧ s.key < t.key
end State

namespace Layers
variable (R : Layers L ω)

def front (w : List I) := (w.map R.left).sum

def walk (R : Layers L ω) : List I → ℕ → List State
  | [],y => [⟨0,y,1⟩]
  | i::w,y => ⟨R.front (i::w),y,L.order (i::w)⟩ :: R.walk w (R.right i + y)

@[simp] lemma front_cons (u) (w : List I) : R.front (u::w) = R.left u + R.front w := rfl

lemma charge (w : List I) : L.charge w = label ω 0 (R.front w) := by
  induction w with
  | nil => simp [Letters.charge,label,front,Prod.mk_zero_zero]
  | cons i w ih =>
    rw [Letters.charge_cons,R.first,ih,front_cons]
    ext <;> simp [label,mul_add]

lemma lead (w : List I) : L.lead w = label ω (L.order w) (R.front w) := by
  rw [Letters.lead,R.damp,R.charge]; ext <;> simp [label]

lemma next_charge (i j y : ℕ) : label ω i j + label ω 0 y = label ω i (j+y) := by
  ext <;> simp [label,mul_add]

lemma walk_map (w : List I) (y : ℕ) :
    (R.walk w y).map (State.charge ω) = (L.costs w).map (·+label ω 0 y) := by
  induction w generalizing y with
  | nil => simp [walk,Letters.costs,Letters.rest,R.lead,front,State.charge,State.slow,Letters.order,next_charge]
  | cons i w ih =>
    rw [walk,List.map_cons,ih,Letters.shifted,R.second,R.lead,next_charge,next_charge]
    rfl

lemma costs (w : List I) : L.costs w = (R.walk w 0).map (State.charge ω) := by
  simp [R.walk_map,label,Prod.mk_zero_zero]

lemma walk_bounds (w : List I) (y : ℕ) (s : State) (hs : s ∈ R.walk w y) :
    s.left ≤ R.front w ∧ y ≤ s.right ∧ s.degree ≤ L.size w := by
  induction w generalizing y with
  | nil =>
    have hh : s=⟨0,y,1⟩ := List.mem_singleton.mp hs
    subst s; exact ⟨le_rfl,le_rfl,le_rfl⟩
  | cons i w ih =>
    rcases List.mem_cons.mp hs with rfl|hs
    · exact ⟨le_rfl,le_rfl,L.size_order _⟩
    obtain ⟨h₁,h₂,h₃⟩ := ih _ hs
    rw [front_cons,Letters.size_cons]
    omega

lemma walk_order (w : List I) (y : ℕ) : (R.walk w y).Pairwise State.Ahead := by
  induction w generalizing y with
  | nil => simp [walk]
  | cons i w ih =>
    refine List.pairwise_cons.mpr ⟨fun s hs => ?_,ih _⟩
    obtain ⟨h₁,h₂,_⟩ := R.walk_bounds w _ s hs
    have h := R.step i
    simp only [State.Ahead,State.key,front_cons]
    omega

end Layers
end Rapid
end Hilbert16.Transfer.Cluster
