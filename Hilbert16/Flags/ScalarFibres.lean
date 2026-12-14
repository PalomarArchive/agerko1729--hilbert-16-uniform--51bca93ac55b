module

public import Hilbert16.Flags.ScalarPath
public import Hilbert16.Flags.DirectionalTracks

@[expose] public section

/-! Scalar equations on nested bands may use different roots.
Coefficient functions always live on the smaller band. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Spectrum
open Exponent TrialSegment
variable {R T : Type*} [CommRing R] [CommRing T] (S : Spectrum 1)

open Transfer Implicit
variable {ι W : Type} {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)
    (x : ι → W) (c p : W → ℂ)

abbrev Family (W : Type) := ℝ → ℕ → W → ℂ → ℂ

def familyArray (c : W → ℂ) (Q : Family W) : ScalarArray (W → ℂ) :=
  fun t k w => Q t.head k w (c w) / k.factorial

def rowValues (Q : Family W) (t : ℝ) (i : ι) := Q t 0 (x i) (p (x i))
def fibres (Q : Family W) (t : ℝ) (k : ℕ) (i : ι) := Q t k (x i)
def delta (i : ι) := p (x i) - c (x i)
def segment (Q : Family W) (t : ℝ) := rows (c ∘ x) (delta x c p) (fibres x Q t)
def reciprocal (c : W → ℂ) (Q : Family W) (w : W) := (Q 0 1 w (c w))⁻¹

variable {x c p} {Q : Family W} {t : ℝ}
abbrev Tracked (x : ι → W) (c p : W → ℂ) (Q : Family W) (t : ℝ) :=
  TaylorTrack l (Complex.re ∘ Z) (delta x c p) (segment x c p Q t)

def Tracked.data (h : Tracked (l := l) (Z := Z) x c p Q t) :
    ScalarTrack hz (pullAt x) t (delta x c p) (rowValues x p Q) (familyArray c Q) where
  values := segment x c p Q t
  valid := h
  child k _ := Rate.zero (.of_forall fun i => by
    change _ / _ - Q (rate t).head k (x i) (c (x i)) / _ = 0
    simp [segment,rows,chord,fibres])
  parent _ := Rate.zero (.of_forall fun i => by simp [segment,rowValues,rows,chord,delta,fibres])

structure Source (x : ι → W) (c p : W → ℂ) (D : Support) (Q : Family W) (F : ι → ℂ) : Prop where
  contains : D.set ⊆ S.realSupport.set
  off : ∀ t ∉ D.set,rowValues x p Q t = 0
  estimate : Support.Transitions l (Complex.re ∘ Z) F D (weighted Z (rowValues x p Q))
  tracks : ∀ t ∈ S.realSupport.set, Tracked (l := l) (Z := Z) x c p Q t

variable {S} {F : ι → ℂ} {D : Support}
theorem Source.bands (h : S.Source (l := l) (Z := Z) x c p D Q F) :
    S.BandRows hz (pullAt x) (delta x c p) F D (rowValues x p Q) (familyArray c Q) :=
  ⟨h.contains,h.off,h.estimate,fun _ ht => ⟨(h.tracks _ ht).data hz⟩⟩


end Hilbert16.Flags.Spectrum
