module

public import Hilbert16.Flags.MaskDamping
public import Hilbert16.Flags.Freezing.Price

@[expose] public section

/-! At a fixed layer all the allowed cutoff weights form a
finite set. The cost of differentiation at a meromorphic pole
is included in the overhead of the intermediate tests. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Implicit
variable {ι : Type} {l : Filter ι}

open Layout Transfer
open scoped Classical
variable {α Y : Type} {m : Filter α} {f : Frame α} {n N : ℕ}
    (L : Layout f m n) (i : Fin (n+1)) (z : ι → Point n Y) (t : ι → ℂ)

def allowed (j : Fin (n+1)) (s : Option (Fin (n+1))) : Prop :=
  L.dep j ∧ i < j ∧ L.child j ≤ i ∧ ∀ k ∈ s,k ≤ i

def weights (p : Point n Y) : Finset ℝ :=
  ((Finset.univ : Finset (Fin (n+1) × Option (Fin (n+1)))).filter
    (fun a => allowed L i a.1 a.2)).image (fun a => compensated a.1 a.2 p)

theorem weight_iff (d : ℝ) (p : Point n Y) : d ∈ weights L i p ↔
    ∃ j s,allowed L i j s ∧ compensated j s p = d := by
  rw [weights,Finset.mem_image]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Prod.exists]

abbrev cost (a : ι) := 1+((z a).1 i).re+costHeight i (t a)

structure Site (l : Filter ι) : Prop where
  large : Tendsto (cost i z t) l atTop
  cover : ∀ C,∀ᶠ a in l,L.Compensation i (z a) 1 (jetPrice i (z a) (t a) C)

variable {L i z t} (H : Site L i z t l)
include H

def Site.masks : Masks l where
  V := cost i z t
  large := H.large
  weights := weights L i ∘ z
  cheap C := by
    filter_upwards [H.cover C] with a ha d hd
    obtain ⟨j,s,⟨hj,ho,hl,hs⟩,rfl⟩ := (weight_iff L i d (z a)).mp hd
    simpa only [one_mul,jetPrice_mul ha.nonneg] using (ha.dominates j s hj ho hl hs).2

theorem Site.damped (a : ι) (b v : ℝ) :
    H.masks.Damped a b v ↔ L.JetDamped i (z a) b v := by
  constructor
  · rintro (rfl|⟨d,hd,h⟩)
    · exact .zero
    obtain ⟨j,s,⟨hj,ho,hl,hs⟩,rfl⟩ := (weight_iff L i d (z a)).mp hd
    exact .cutoff j s hj ho hl hs h
  intro h
  cases h with
  | zero => exact .inl rfl
  | cutoff j s hj ho hl hs hb =>
    exact .inr ⟨_,(weight_iff L i _ (z a)).mpr ⟨j,s,⟨hj,ho,hl,hs⟩,rfl⟩,hb⟩


end Hilbert16.Flags.Response
