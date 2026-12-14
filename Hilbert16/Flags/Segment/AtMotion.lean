module

public import Hilbert16.Flags.Segment.LiveCurve
public import Hilbert16.Flags.Segment.Arrival
public import Hilbert16.Flags.Segment.TrackPhase

@[expose] public section

/-! At the actual ordinary input, parent and child use the
same regenerated scales until the implicit substitution.
The gluing and collar estimates share one fixed threshold. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
local notation "ℛ" => T.points 0 (T.zone i)

variable {g : β × ℂ → Point n (ι→ℂ)}

variable {q : ℕ} {J : Set (ι→ℂ)} {D : Tree n (ι→ℂ) (q+1)} {h : q+1 ≤ n+1}
    (hd : L.TargetTree M y bg J D h)
include hd

theorem TargetTree.next (t : ℝ) :
    L.TargetTree M y bg J (D.next t) ((Nat.le_succ _).trans h) :=
  ⟨hd.legal.unroll.2 t,hd.border.2 t,hd.frozen.2 t⟩

theorem TargetTree.at_motion [l.NeBot] [m.NeBot] (hc : L.FreezeContext M y bg) (hA : M ≤ A)
    (hp : 2 ≤ U) (hs : T.Restores bg (top h) g) (ht : T.Tracks (top h) g)
    (hm : T.MasterTrial y bg (top h) g) :
    T.NearRow (top h) (D.root ∘ g) ∧ Tree.Crossing g g (coord (top h) ∘ g) (T.narrow (top h) 0) D := by
  obtain ⟨S,hS⟩ := hd.frozen.1
  exact ⟨hs.nearRow ht hm hc hA hp (hS A hA),hd.border.narrow_crossing hc hp hm 0⟩

end Hilbert16.Flags.Layout
