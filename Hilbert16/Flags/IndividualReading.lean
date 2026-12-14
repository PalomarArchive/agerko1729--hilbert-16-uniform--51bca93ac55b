module

public import Hilbert16.Flags.IndividualZone
public import Hilbert16.Flags.DeckRoute

@[expose] public section

/-! Agreement near the moving active points passes to the
individual test. One active width suffices for each level. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.Moving
open Complexify Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B A U p : ℝ} {drift : Option ℝ} (T : L.Moving m A B U p drift)
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {g : β × ℂ → Point n (ι→ℂ)}

local notation "ℛ" => T.points 0 (T.zone i)

variable {X Y' : β × ℂ → Y}

def AgreesAt (i : Fin (n+1)) (X Y' : β × ℂ → Y) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in T.points 0 (T.active i δ),
    (fun z => X (x.1,z)) =ᶠ[𝓝 x.2] (fun z => Y' (x.1,z))

variable {T}
attribute [local irreducible] points
theorem AgreesAt.each (h : T.AgreesAt i X Y') : ∀ᶠ a in m,(T.D a).moving.AgreesAt i (restrictAt a X) (restrictAt a Y') := by
  obtain ⟨δ,hd,h⟩ := ((TestPath.small_parameters one_pos).and h).exists
  filter_upwards [T.individual h] with a ha
  filter_upwards [TestPath.small_parameters hd.1] with ε he
  exact ha.filter_mono ((T.D a).moving.active_mono i 0 ⟨he.1,he.2.trans hd.2⟩ hd he.2)

variable [m.NeBot]
lemma AgreesAt.joint (h : T.AgreesAt i X Y') {j : Fin (n+1)} (hj : i = j ∨ i = prev j)
    {s : Filter (β × ℂ)} (hs : s = T.narrow j 0 ∨ s = T.flank j 0) : X =ᶠ[s] Y' := by
  obtain ⟨δ,hd,h⟩ := ((TestPath.small_parameters one_pos).and h).exists
  have hh : s ≤ T.points 0 (T.active i δ) := by
    rcases hs with rfl|rfl <;> rcases hj with rfl|rfl
    · exact fun _ he => (T.collar_active _ 0 hd).mono (fun _ ha => ha he)
    · exact T.narrow_child _ 0 hd
    · exact T.flank_active _ 0 hd
    exact T.flank_child_active _ 0 hd
  exact (h.filter_mono hh).mono fun _ hz => hz.eq_of_nhds

end Hilbert16.Flags.Layout.Moving

