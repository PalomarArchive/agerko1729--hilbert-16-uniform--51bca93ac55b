module

public import Hilbert16.Flags.ScalarSection

@[expose] public section

/-! Transform the transition of a sampled coefficient tree
into the Taylor data for scalar implicit substitution. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type*} [CommRing R] [CommRing T] (S : Spectrum 1)

open Transfer Implicit
variable {ι W : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)
    (x : ι → W) (c p : W → ℂ)

variable {n q : ℕ} {Y : Type} (D : Tree n Y (q+1))
    (j : Fin (n+1)) (s : W → ℂ → Point n Y)

def landing (i : ι) := s (x i) (p (x i))

variable {x c p D s S} {Q : Family W}
def Extends (Q : Family W) (s : W → ℂ → Point n Y) (D : Tree n Y (q+1)) : Prop :=
  ∀ t w z, Q t 0 w z = (D.next t).root (s w z)

theorem Extends.piece (h : Extends Q s D) (he : Layout.coord j ∘ landing x p s =ᶠ[l] Z) (t : ℝ) :
    Layout.sidePiece j D t ∘ landing x p s =ᶠ[l] weighted Z (rowValues x p Q) t := by
  rw [weighted_eq]
  filter_upwards [he] with i hi
  simp only [Layout.sidePiece,comp_apply,Pi.mul_apply,Expansion.weight,rowValues,h t,landing] at *
  rw [hi]

variable {j}
theorem Extends.source (h : Extends Q s D) (he : Layout.coord j ∘ landing x p s =ᶠ[l] Z)
    (hd : D.support.set ⊆ S.realSupport.set) (ho : ∀ t ∉ D.support.set,D.next t = 0)
    (ht : ∀ a, Expansion.Estimate l (Complex.re ∘ Z) (Layout.sideTail j D a ∘ landing x p s) a)
    (hj : ∀ t ∈ S.realSupport.set, Tracked (l := l) (Z := Z) x c p Q t) :
    S.Source (l := l) (Z := Z) x c p D.support Q (D.root ∘ landing x p s) := by
  refine ⟨hd,fun t hv => funext fun i => ?_,fun a => ?_,hj⟩
  · simp only [rowValues,h t,ho t hv,Tree.zero_root,Pi.zero_apply]
  obtain ⟨C,hC⟩ := ht a
  refine ⟨C,?_⟩
  filter_upwards [hC,(eventually_all_finset (D.support.cut a)).mpr (fun t _ => h.piece j he t)] with i hi hv
  simp only [Layout.sideTail,comp_apply,Pi.sub_apply,Finset.sum_apply] at *
  rwa [Finset.sum_congr rfl hv] at hi


end Hilbert16.Flags.Spectrum
