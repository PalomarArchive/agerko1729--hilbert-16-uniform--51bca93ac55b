module

public import Hilbert16.Flags.MaskSense
public import Hilbert16.Flags.MaskPin

@[expose] public section

/-! Local holomorphic representatives can be chosen after fixing
the input family, provided each agrees to all required finite orders
up to cutoff errors. -/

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

namespace Masks
variable {M : Masks l}


def Live (M : Masks l) (x : ι → X) (f : ι → X → Y) := ∃ q,M.Formula x f q

namespace Live
variable {x' : ι → X}

theorem shift (h : M.Live x f) (he : x =ᶠ[l] x') : M.Live x' f :=
  ⟨_,h.choose_spec.shift he⟩

theorem exp (h : M.Live x f) (k : ℕ) : ExpJets l M.V k f x := (h.choose_spec.pair k).exp

theorem bound (h : M.Live x f) : ExpBound l M.V (read f x) :=
  ((h.exp 0).size 0 le_rfl).of_le (.of_forall fun _ => by rw [norm_iteratedFDeriv_zero])

theorem comp (hg : M.Live (read f x) g) (hf : M.Live x f) : M.Live x (compose g f) :=
  ⟨_,hg.choose_spec.comp hf.choose_spec⟩

theorem prod {b : ι → X → E} (h : M.Live x f) (ht : M.Live x b) :
    M.Live x (fun i y => (f i y,b i y)) := ⟨_,h.choose_spec.prod ht.choose_spec⟩

theorem congr {b : ι → X → Y} (h : M.Live x f) (hb : Agrees l x f b) : M.Live x b :=
  ⟨_,h.choose_spec.congr hb (.of_forall fun _ => .rfl)⟩

variable [IsScalarTower ℝ ℂ X] [IsScalarTower ℝ ℂ Y]
theorem linear (T : X →L[ℂ] Y) (ht : ExpBound l M.V (T ∘ x)) : M.Live x (fun _ => T) :=
  ⟨_,.pure (fun _ => M.projection (T.restrictScalars ℝ) ht) (.of_forall fun _ => T.analyticAt _)⟩

theorem implicit [CompleteSpace X] [CompleteSpace Y] {K : ι → X × Y → Y}
    (hK : M.Live (read (Reexpansion.graph f) x) K)
    (hz : ∀ᶠ i in l,ContinuousAt (f i) (x i) ∧ ∀ᶠ z in 𝓝 (x i),K i (z,f i z) = 0)
    (hu : ∀ᶠ i in l,IsUnit (ds (K i) (x i,f i (x i))))
    (he : ExpBound l M.V (fun i => Ring.inverse (ds (K i) (x i,f i (x i)))))
    (hv : ExpBound l M.V (read f x)) : M.Live x f :=
  ⟨_,hK.choose_spec.implicit hz hu he hv⟩

end Live
end Masks
end Hilbert16.Flags.Response
