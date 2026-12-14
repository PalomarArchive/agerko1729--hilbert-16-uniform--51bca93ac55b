module

public import Hilbert16.Insertion.Residual

@[expose] public section

/-!
# Placing a real reference tree on one independent chart

The map, its dimension bound and the weighted field limit
are returned together. This step uses no power estimates
for derivatives of a re-expanded formula.
-/

noncomputable section
open Function Filter Topology
namespace Hilbert16.Insertion
open Elimination Box Reexpansion Reexpansion.External
variable {B : Box} {L : HitFloor} {F : B.Scalar} {D : Chart} {k : ℕ}

namespace Insert
variable (U : Insert B L D)

def map (z) := pair B (U.old z) (U.width z)

theorem map_hit : ∀ᶠ i in atTop, U.map (D.box.atHit i) = (external B L).atHit (U.σ i) :=
  U.hit.mono fun _ hi => congrArg₂ (pair B) hi.1 hi.2

theorem map_cont : ∀ᶠ i in atTop, ContinuousAt U.map (D.box.atHit i) :=
  U.cont.mono fun _ hi => (hi.1.fst.prodMk hi.2).prodMk hi.1.snd

theorem map_unique : ∀ᶠ i in atTop, ∀ᶠ z in 𝓝 (D.box.atHit i), U.map z = U.map (D.box.atHit i) → z = D.box.atHit i :=
  U.unique.mono fun _ h => h.mono fun _ hu he => hu (congrArg (input B) he) (congrArg (External.width B) he)

theorem small : Tendsto (U.width ∘ D.box.slice) D.box.slices (𝓝 0) :=
  slice_small U.mono ((L.zero.comp U.inc.tendsto_atTop).congr' (U.hit.mono fun _ h => h.2.symm))

theorem large : Tendsto (U.old ∘ D.box.slice) D.box.slices B.ranges := by
  have he := ((B.hx.comp U.inc.tendsto_atTop).comp
    (show Tendsto Prod.fst D.box.slices atTop from tendsto_fst)).congr' (U.fixed.mono fun _ h => h.symm)
  exact he.prodMk U.ordinary

end Insert

variable (T : Pending B F L k) (R : Insert T.D T.H D)
  (ht : T.test = 0 ∨ D.Monomial (T.test ∘ R.old))

def place : Placement T D :=
  ⟨R.σ,R.inc,R.map,R.map_hit,R.fixed,R.ordinary,R.mono,ht,R.pos⟩

def complete : Insert B L D where
  σ := T.R.σ ∘ R.σ
  inc := T.R.inc.comp R.inc
  dim := by
    have h : T.D.dim ≤ B.dim := T.R.dim
    exact R.dim.trans (Nat.add_le_add_right h 1)
  old := (place T R ht).restore
  width := R.width
  hit := by
    filter_upwards [R.inc.tendsto_atTop.eventually T.R.hit,R.map_hit] with i hi he
    have h := (congrArg T.R.map he).trans hi
    refine ⟨congrArg (input B) h,?_⟩
    exact (T.retain _).symm.trans (congrArg (External.width B) h)
  cont := by
    filter_upwards [R.inc.tendsto_atTop.eventually T.R.cont,R.map_hit,R.map_cont,R.cont] with i hi he hc hw
    rw [← he] at hi
    exact ⟨(input_cont B).continuousAt.comp (hi.comp hc),hw.2⟩
  unique := by
    filter_upwards [R.inc.tendsto_atTop.eventually T.R.unique,R.map_hit,R.map_cont,R.map_unique] with i hi he hc hu
    rw [← he] at hi
    filter_upwards [hc.eventually hi,hu] with z hi hu hx hw
    have hs : External.width B (T.R.map (R.map z)) = External.width B (T.R.map (R.map (D.box.atHit i))) :=
      (T.retain (R.map z)).trans (hw.trans (T.retain (R.map (D.box.atHit i))).symm)
    exact hu (hi ((both _ _).symm.trans ((congrArg₂ (pair B) hx hs).trans (both _ _))))
  fixed := (place T R ht).old_free
  ordinary := tendsto_snd.comp (place T R ht).arrives
  mono := R.mono
  pos := R.pos

def Estimate (R : Insert B L D) (F : B.Scalar) (k : ℕ) : Prop :=
  Tendsto (fun t => F (R.old (D.box.slice t)) / R.width (D.box.slice t)^k) D.box.slices (𝓝 0)

theorem estimate : Estimate (complete T R ht) F k := (place T R ht).estimate

end Hilbert16.Insertion
