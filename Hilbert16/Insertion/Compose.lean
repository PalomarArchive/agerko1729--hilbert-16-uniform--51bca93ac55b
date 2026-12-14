module

public import Hilbert16.Insertion.Signs

@[expose] public section

/-! Prepending completed changes of variables to a width insertion. -/

noncomputable section
open Function Filter Topology
namespace Hilbert16.Insertion.Insert
open Elimination Box
variable {B D : Box} {L : HitFloor} {E : Chart} (T : Insert D L E)

def args (q : ℕ × E.box.Y) := (T.σ q.1,(T.old (E.box.slice q)).2)
theorem approach : Tendsto T.args E.box.slices D.slices :=
  (T.inc.tendsto_atTop.comp tendsto_fst).prodMk T.ordinary

theorem on_slice : T.old ∘ E.box.slice =ᶠ[E.box.slices] D.slice ∘ T.args :=
  T.fixed.mono fun _ he => Prod.ext he rfl

theorem unit_pull {u : D.Scalar} (h : D.Stable u) : E.box.Stable (u ∘ T.old) := by
  obtain ⟨c,hc,ht⟩ := h
  exact ⟨c,hc,(ht.comp T.approach).congr' (T.on_slice.symm.mono fun _ he => congrArg u he)⟩

theorem mono_pull {D : Chart} {T : Insert D.box L E} (h : ∀ a, E.Monomial (D.W.monomial a ∘ T.old))
    {u : D.Scalar} (hm : D.Monomial u) : E.Monomial (u ∘ T.old) := by
  obtain ⟨a,ha⟩ := hm
  refine ((h a).mul (Chart.monomial_of_stable (B := E) (T.unit_pull ha))).congr ?_
  exact Eventually.of_forall fun _ => mul_div_cancel₀ _ (D.W.pos _ _).ne'

def prepend (R : B.Change D) (T : Insert D (L.pull R.inc.tendsto_atTop) E) : Insert B L E where
  σ := R.σ ∘ T.σ
  inc := R.inc.comp T.inc
  dim := T.dim.trans (Nat.add_le_add_right R.dim 1)
  old := R.map ∘ T.old
  width := T.width
  hit := by
    filter_upwards [T.hit,T.inc.tendsto_atTop.eventually R.hit] with i hi he
    exact ⟨(congrArg R.map hi.1).trans he,hi.2⟩
  cont := by
    filter_upwards [T.hit,T.inc.tendsto_atTop.eventually R.cont,T.cont] with i hi he hc
    rw [← hi.1] at he
    exact ⟨he.comp hc.1,hc.2⟩
  unique := by
    filter_upwards [T.hit,T.inc.tendsto_atTop.eventually R.unique,T.cont,T.unique] with i hi he hc hu
    rw [← hi.1] at he
    filter_upwards [hc.1.eventually he,hu] with z he hu hx hw
    exact hu (he hx) hw
  fixed := by
    filter_upwards [T.approach.eventually R.fixed,T.on_slice] with z he hu
    exact (congrArg (Prod.fst ∘ R.map) hu).trans he
  ordinary := (R.ordinary.comp T.approach).congr' (T.on_slice.symm.mono fun _ he => congrArg (Prod.snd ∘ R.map) he)
  mono := T.mono
  pos := T.pos

end Hilbert16.Insertion.Insert
