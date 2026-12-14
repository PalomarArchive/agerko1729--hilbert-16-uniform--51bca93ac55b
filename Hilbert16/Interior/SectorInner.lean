module

public import Hilbert16.Interior.SectorLastClock

@[expose] public section

/-! # Inner sector kernels for either size of the second clock -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving Sector
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : Point n Y → ℂ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {J' : Set Z} {g : Y → Z}
    {b s δ ρ a : ℝ} (H : Row J' b s)

variable [CompleteSpace Z] [CompleteSpace Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {P}
    (X : P.Amplitude) (hr : L.dep r) (hj : X.j < r) (hp : 0 < ρ) (ha : 0 ≤ a)
    (hs : 0 ≤ s) (hu : s ≤ 1) (hk : AnalyticOnNhd ℂ g J) (hg : MapsTo g J J')
include hr hj hp ha hs hu hk hg

theorem inner_static (ho : IsOpen J') (hB : AnalyticOnNhd ℂ (bg r) J) (ht : L.child r ≤ X.j) (e : Bool) (F : Y → ℂ) (hf : AnalyticOnNhd ℂ F J)
    (hv : ∀ y ∈ J,F y ∈ (half e b).region ∧ 1 ≤ ‖F y‖) (he : X.Proportion r ρ s (F ∘ Prod.snd)) :
    P.Normal (fun w => H.read e (ρ*‖w.1 r‖-a) (F w.2) (X.value w) (g w.2))
      r.isLt.le (fun y => H.fn e 0 (F y,g y)) := by
  let D := Window.bounded H X hr hj ht hp hs hu le_rfl hk hg e F hf hv he
  exact D.static_release ha rfl ho hB (fun j y => H.fn e j (F y,g y))
    (fun j y hy => (H.hol e j _ ⟨(hv _ hy).1,hg hy⟩).comp_of_eq ((hf _ hy).prod (hk _ hy)) rfl) (fun _ => rfl)

theorem inner_moving [l.NeBot] (ho : IsOpen J') (hB : AnalyticOnNhd ℂ (bg r) J) (ht : L.child r ≤ max X.j t) (hi : t < r)
    (hd : L.dep t) (hbuf : ∀ {A},P.SafeBook A → L.GapBuffer A)
    (hc : P.Ready (L.coeff t)) (hb : AnalyticOnNhd ℂ (bg t) J)
    (E : Carrier J) (he : X.Proportion r ρ s (E.arg t)) :
    P.Normal (fun w => H.read (Tree.sign w) (ρ*‖w.1 r‖-a) (E.arg t w) (X.value w) (g w.2))
      r.isLt.le (H.jet 0 0 ∘ g) := by
  rcases le_or_gt t X.j with h|h
  · rw [max_eq_left h] at ht
    let D := Window.moving H X hr hj ht hp hs hu le_rfl hk hg E h he
    exact D.fixed_release ha rfl ho hB E h hd hc hb (fun _ => rfl)
  rw [max_eq_right h.le] at ht
  let D := Window.moving H X hr hi ht hp hs hu h.le hk hg E le_rfl he
  exact D.clock_release ha E rfl hd hbuf ho rfl h hc hb hB

end Canvas
end Hilbert16.Flags.Layout
