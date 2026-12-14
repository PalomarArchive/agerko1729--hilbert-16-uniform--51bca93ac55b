module

public import Hilbert16.Flags.SecantGrade

@[expose] public section

/-! Schur elimination of one velocity modulo errors
smaller than every exponential rate. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Spectrum Expansion Implicit
variable {X : Type} {l : Filter X} {Z : X → ℂ}
    (hz : Tendsto (Complex.re ∘ Z) l atTop)
local notation "U" => Complex.re ∘ Z
local notation "G" => valueGrade hz


namespace Grade
variable {T : Type} [CommRing T] (L : Grade T)

def flat : AddSubgroup T where
  carrier := {f | ∀ a,L.holds a f}
  zero_mem' := L.zero
  add_mem' := fun h k a => L.add (h a) (k a)
  neg_mem' := fun h a => L.neg (h a)

def Priced (f : T) := ∃ a,L.holds a f

variable {L} {f g : T}

theorem Priced.mul_flat (h : L.Priced f) (k : g ∈ L.flat) : f*g ∈ L.flat := by
  obtain ⟨a,ha⟩ := h
  intro r;simpa only [add_sub_cancel] using L.mul ha (k (r-a))

theorem Priced.flat_mul (h : L.Priced f) (k : g ∈ L.flat) : g*f ∈ L.flat := by
  rw [mul_comm]; exact h.mul_flat k

variable {I J : Type} [Fintype I] [Fintype J]
    (a : I → T) (b : T) (v : I → J → T) (w : J → T) (d : J → T) (k : T) (y : J → T)

def dot (v d : J → T) := ∑ j,v j*d j
def restrictSlope (v w d : J → T) (k : T) (j : J) := v j-dot v d*k*w j

theorem collect_dot :
    (∑ j,(y j-(∑ i,a i*v i j)-b*w j)*d j) = dot y d-(∑ i,a i*dot (v i) d)-b*dot w d := by
  simp only [dot,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem restrict_flat (hk : L.Priced k) (hw : ∀ j,L.Priced (w j)) (hd : ∀ j,L.Priced (d j))
    (hu : b*(1-dot w d*k) ∈ L.flat) (hv : dot y d ∈ L.flat)
    (h : ∀ j,y j-(∑ i,a i*v i j)-b*w j ∈ L.flat) :
    b+(∑ i,a i*dot (v i) d)*k ∈ L.flat ∧
    ∀ j,y j-∑ i,a i*restrictSlope (v i) w d k j ∈ L.flat := by
  have hs : (∑ j,(y j-(∑ i,a i*v i j)-b*w j)*d j) ∈ L.flat :=
    L.flat.sum_mem fun j _ => (hd j).flat_mul (h j)
  rw [collect_dot] at hs
  have hb := L.flat.add_mem hu (hk.flat_mul (L.flat.sub_mem hv hs))
  have hc : b+(∑ i,a i*dot (v i) d)*k ∈ L.flat := by
    convert hb using 1;ring
  refine ⟨hc,fun j => ?_⟩
  have h₁ := L.flat.add_mem (h j) ((hw j).flat_mul hc)
  simp only [restrictSlope,mul_sub,Finset.sum_sub_distrib,← mul_assoc,← Finset.sum_mul]
  convert h₁ using 1;ring

end Grade


end Hilbert16.Flags
