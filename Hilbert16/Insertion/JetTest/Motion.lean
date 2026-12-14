module

public import Hilbert16.Insertion.AxialGap
public import Hilbert16.Insertion.JetTest.Taylor

@[expose] public section

/-! Mixed derivative bounds for motions. The locations themselves
may be unbounded. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.JetTest
open Elimination Box
open Implicit Flags TrialSegment
variable {V W Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ι : Type*} {l : Filter ι} {U : ι → ℝ} {x : ι → V} {f g : V → W} {a : ℝ}

def Rates (l : Filter ι) (U : ι → ℝ) (x : ι → V) (a : ℝ) (f : V → W) := ∀ k,JetRate l U x 0 k a f

structure Motion (l : Filter ι) (U : ι → ℝ) (x : ι → V) (f : V → W) : Prop where
  near : NearDiff l x f
  speed : Rates l U x 0 (fderiv ℝ f)

lemma Rates.motion (h : Rates l U x 0 f) : Motion l U x f :=
  ⟨(h 1).2.1,fun k => by simpa only [sub_zero] using (h (k+1)).2.2⟩

namespace Motion
variable (h : Motion l U x f) (hu : Tendsto U l atTop)
include h hu

lemma post (L : W →L[ℝ] Y) : Motion l U x (L ∘ f) := by
  let T := ContinuousLinearMap.compL ℝ V W Y L
  have hh : ∀ᶠ i in l,∀ᶠ z in 𝓝 (x i),HasFDerivAt (L ∘ f) (T (fderiv ℝ f z)) z :=
    h.near.mono fun _ hi => hi.mono fun z hz => L.hasFDerivAt.comp z hz.hasFDerivAt
  exact ⟨(NearDiff.has hh).1,fun k => ((h.speed k).linear hu T).congr (NearDiff.has hh).2⟩

lemma add (hg : Motion l U x g) : Motion l U x (f+g) := by
  have hh : ∀ᶠ i in l,∀ᶠ z in 𝓝 (x i),HasFDerivAt (f+g) (fderiv ℝ f z+fderiv ℝ g z) z := by
    filter_upwards [h.near,hg.near] with i hi hj
    filter_upwards [hi,hj] with z hz hw
    exact hz.hasFDerivAt.add hw.hasFDerivAt
  exact ⟨(NearDiff.has hh).1,fun k => ((h.speed k).add (hg.speed k) hu).congr (NearDiff.has hh).2⟩

lemma lift : Motion (zone l) (U ∘ Prod.fst) (sample x) (constantAlong f) := by
  have hh : ∀ᶠ i in zone l,∀ᶠ z in 𝓝 (sample x i),
      HasFDerivAt (constantAlong f) (liftSecond (fderiv ℝ f z.2)) z := by
    filter_upwards [tendsto_fst.eventually h.near] with i hi
    filter_upwards [(continuous_snd.tendsto (sample x i)).eventually hi] with z hz
    exact hz.hasFDerivAt.comp z (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt
  refine ⟨(NearDiff.has hh).1,fun k => ?_⟩
  exact (JetRate.linear (constantAlong_bound hu (h.speed k)) (hu.comp tendsto_fst) liftSecond).congr (NearDiff.has hh).2

lemma pull {q : Filter W} {g : W → Y} [CompleteSpace Y] (ht : Tendsto (f ∘ x) l q) (hg : Core q g) :
    Rates l U x 0 (g ∘ f) :=
  fun k => rate_comp hu h.near (h.speed k) (hg.rate ht hu)

end Motion

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
lemma path_motion (S : Reexpansion.Segment V W Y) (hu : Tendsto U l atTop)
    (hb : Motion l U x S.base) (hp : Rates l U x 0 S.pivot) :
    Motion (zone l) (U ∘ Prod.fst) (sample x) S.path := by
  have hv : Tendsto (U ∘ Prod.fst) (zone l) atTop := hu.comp tendsto_fst
  have ht (k) : Bounds l U x k 0 Prod.fst := by
    apply JetRate.clm hv (ContinuousLinearMap.fst ℝ ℝ V)
    apply Rate.bounded hv (B:=1)
    filter_upwards [tendsto_snd.eventually (mem_principal_self (Icc (0:ℝ) 1))] with i hi
    change ‖i.2‖ ≤ 1; rw [Real.norm_of_nonneg hi.1]; exact hi.2
  have hh : Rates (zone l) (U ∘ Prod.fst) (sample x) 0 (fun z : ℝ × V => z.1 • (S.pivot z.2 • S.direction)) := by
    intro k
    have ha := JetRate.bilin (constantAlong_bound hu (hp k)) (JetRate.const hv S.direction) hv (ContinuousLinearMap.lsmul ℝ ℝ)
    have he := JetRate.bilin (ht k) ha hv (ContinuousLinearMap.lsmul ℝ ℝ)
    simp only [zero_add] at he
    exact he
  exact (hb.lift hu).add hv hh.motion

end Hilbert16.Insertion.JetTest

