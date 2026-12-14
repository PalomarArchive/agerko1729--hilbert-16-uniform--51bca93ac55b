module

public import Hilbert16.Flags.Segment.Restore

@[expose] public section

/-! Uniform assertions on moving zones hold along each
sufficiently late individual path. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.Moving
open Complexify Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B A U p : ℝ} {drift : Option ℝ} (T : L.Moving m A B U p drift)
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {g : β × ℂ → Point n (ι→ℂ)}

local notation "ℛ" => T.points 0 (T.zone i)


def restrictAt (a : β) (g : β × ℂ → Y) (x : ℝ × ℂ) := g (a,x.2)

lemma individual {k : ℕ} {O : β → Set ℂ} {P : β × ℂ → Prop} (hp : ∀ᶠ x in T.points k O,P x) :
    ∀ᶠ a in m, ∀ᶠ x in (T.D a).moving.points 0 (fun _ => O a),P (a,x.2) := by
  filter_upwards [T.every.mp hp] with a ha
  refine (T.D a).moving.every.mpr ?_
  filter_upwards [eventually_ge_atTop (T.stage k a)] with u hu z hz hv
  exact ha _ hz (((hu.trans (le_max_right _ _)).trans ((T.D a).moving.stage_start 0 _)).trans hv)

attribute [local irreducible] points TestPath.zone

lemma each {P : β × ℂ → Prop} (hp : ∀ᶠ x in ℛ,P x) :
    ∀ᶠ a in m, ∀ᶠ x in (T.D a).moving.points 0 ((T.D a).moving.zone i),P (a,x.2) :=
  T.individual (k:=0) (O:=T.zone i) (P:=P) hp

variable {T}

lemma Costs.each {F : β × ℂ → ℂ} (h : T.Costs i 0 (T.zone i) F) :
    ∀ᶠ a in m,(T.D a).moving.Costs i 0 ((T.D a).moving.zone i) (restrictAt a F) := by
  obtain ⟨δ,hd,r,hr,h⟩ := h
  exact (T.each h).mono fun _ hv => ⟨δ,hd,r,hr,hv⟩

lemma Restores.each (h : T.Restores bg i g) :
    ∀ᶠ a in m,(T.D a).moving.Restores bg i (restrictAt a g) := by
  choose C hC using h.bound
  filter_upwards [T.each h.expression,eventually_all.mpr (fun j => T.each (h.smooth j)),
    eventually_all.mpr (fun j => T.each (hC j)),eventually_all.mpr (fun j => (h.defect j).each),
    T.each h.cover] with a he hs hb hc hh
  exact ⟨he,hs,fun j => ⟨C j,hb j⟩,hc,hh⟩

end Hilbert16.Flags.Layout.Moving


