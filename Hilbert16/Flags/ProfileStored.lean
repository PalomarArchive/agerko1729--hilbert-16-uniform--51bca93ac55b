module

public import Hilbert16.Flags.Variations.VelocityLimited

@[expose] public section

/-! Slope records and the numerator derivatives of all
directions persist under the same transport of trees. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ}
    {L : Layout f l n} {bg : Fin (n+1)→(ι→ℂ)→ℂ} {y : ι→ℝ} {P : Profile n ι}
    {C H : L.Register bg y} {J K : Set (ι→ℂ)}
    {D : Tree n (ι→ℂ) (n+1)} {m : Filter β} {R : β → L.Register bg y}
    {v : ι→ℂ}
open scoped Classical
local notation "Y" => (ι→ℂ)

omit [Fintype ι] in
private lemma central_self (U : Tree n Y q) : Panels.Central (fun _ => id) U U := by
  induction q with
  | zero => trivial
  | succ q ih => exact ⟨rfl,ih _⟩

theorem Register.Refines.transports (h : H.Refines C) (hk : K⊆J) (q : ℕ) :
    C.panel.Transports H.panel J K q := fun U hu =>
  ⟨U,⟨hu.legal.restrict hk,h.checked hu.checked⟩,rfl,id,fun hc => ⟨hc,rfl,central_self U⟩⟩

namespace Profile

def Stored (P : Profile n ι) (C : L.Register bg y) (J : Set Y) := P.Record C J ∧ P.VelocityRecord C J

variable (h : P.Stored C J)
include h

theorem Stored.transport (ht : C.panel.Transports H.panel J K (n+1)) : P.Stored H K :=
  ⟨h.1.transport ht,h.2.transport ht⟩

theorem Stored.restrict (hk : K⊆J) : P.Stored C K :=
  h.transport ((Register.Fewer.refines ⟨fun _ => Subset.rfl,fun _ => Subset.rfl⟩).transports hk _)

theorem Stored.controls (ht : Tightens C J m R) :
    ∀ᶠ t in m,P.Safety (R t) ∧ ∀ v,P.Limited (R t) v :=
  h.2.controls h.1 ht

theorem Stored.step (hf : C.panel.Fits J D) (hc : D.Clean) (hv : (P.motion L bg v).partialTip D (lift y)≠0)
    (hd : Nonempty ((P.motion L bg v).Derivative L bg D C J))
    (hs : ∀ j,Nonempty ((P.motion L bg (Pi.single j (1:ℂ))).Derivative L bg D C J)) :
    (P.step v D).Stored C J := by
  refine ⟨⟨h.1.1,h.1.2,Entry.latest hf hc hd.some hv⟩,h.2,fun j => ?_⟩
  let u := (hs j).some
  exact ⟨u.tree,u.fits,u.clean,fun i => u.rows _ i.isLt⟩

end Profile
end Hilbert16.Flags.Layout
