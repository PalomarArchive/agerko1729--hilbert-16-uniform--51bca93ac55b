module

public import Hilbert16.Flags.ResponseChain
public import Hilbert16.Flags.ResponseError

@[expose] public section

/-! A flat discrepancy of real jets from holomorphic jets
gives a trial track using actual horizontal derivatives. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}

variable (P : Probe V) (G : P.I → ℂ → ℂ)
open CauchyGreen Complex

structure Probe.Jets : Prop where
  smooth : ∀ k : ℕ, ∀ᶠ i in P.l, ContDiffAt ℝ k (G i) (P.anchor i)
  growth : ∀ k, Rate P.l (Complex.re ∘ P.z) 0 (fun i => iteratedFDeriv ℝ k (G i) (P.anchor i))
  bar : ∀ k a, Rate P.l (Complex.re ∘ P.z) a (fun i => dbar (axis 1 k (G i)) (P.anchor i))

variable {P G}
theorem Probe.Jets.of_hol
    (hs : ∀ k : ℕ, ∀ᶠ i in P.l, ContDiffAt ℝ k (G i) (P.anchor i))
    (hg : ∀ k, Rate P.l (Complex.re ∘ P.z) 0 (fun i => iteratedFDeriv ℝ k (G i) (P.anchor i)))
    (he : ∀ k, ∃ E : P.I → ℂ → ℂ, (∀ᶠ i in P.l,AnalyticAt ℂ (E i) (P.anchor i)) ∧
      ∀ a, Rate P.l (Complex.re ∘ P.z) a (fun i => iteratedFDeriv ℝ (k+1) (G i - E i) (P.anchor i))) :
    P.Jets G := by
  refine ⟨hs,hg,fun k a => ?_⟩
  obtain ⟨E,hE,hd⟩ := he k
  refine (hd a).of_le ?_
  filter_upwards [hs (k+1),hE] with i hi ht
  rw [Nat.cast_succ] at hi
  exact axis_defect hi ht norm_one

variable {l : Filter ι} {Z : ι → ℂ} (hz : Tendsto (Complex.re ∘ Z) l atTop)
  (x : ι → W) (c p : W → ℂ) (s : W → ℂ → V)

def test : Probe V where
  I := ι × ℝ
  l := zone l
  z := Z ∘ Prod.fst
  large := hz.comp tendsto_fst
  sample q := s (x q.1)
  anchor q := chord (c ∘ x) (delta x c p) q.1 q.2

def fields (Q : ℝ → V → ℂ) : Family W :=
  fun t k w => axis 1 k (Q t ∘ s w)

variable {hz x c p s} {Q : ℝ → V → ℂ} {t : ℝ}

theorem Probe.Jets.along (h : (test hz x c p s).Jets (fun q => Q t ∘ (test hz x c p s).sample q))
    (hd : Rate l (Complex.re ∘ Z) 0 (delta x c p)) :
    Tracked (l := l) (Z := Z) x c p (fields s Q) t := by
  refine Directional.track hz ⟨fun k => ?_,fun k => ?_,fun k a => ?_,h.bar⟩ hd
  · filter_upwards [h.smooth (k+1)] with q hq
    rw [Nat.cast_succ] at hq
    exact axis_diff hq
  · refine (h.growth k).of_le ?_
    filter_upwards [h.smooth k] with q hq
    exact axis_bound hq norm_one
  refine Rate.zero (.of_forall fun q => ?_)
  simp only [uncurry,rows,fibres,fields,axis_next,direction,sub_self]


end Hilbert16.Flags.Response
