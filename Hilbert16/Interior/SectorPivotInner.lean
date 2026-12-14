module

public import Hilbert16.Interior.SectorPowers

@[expose] public section

/-! # Lateral sector series at a normalized inner endpoint -/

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

namespace Pivots
variable [l.NeBot] (D : Pivots L r)
    {u : Y → ℂ} (B' : Carrier J)

def tag (e : Bool) (w : Point n Y) := if D.t=0 then e else Tree.sign w

def read (e : Bool) (a : ℝ) (u : Y → ℂ) (g : Y → Z) (bg : Fin (n+1) → Y → ℂ) (w : Point n Y) :=
  H.read (D.tag e w) (D.v*‖w.1 r‖-a) (B'.val w.2*D.clock w) (D.ratio bg s w*u w.2) (g w.2)

def value (e : Bool) (g : Y → Z) (y : Y) :=
  if D.t=0 then H.fn e 0 (B'.val y,g y) else H.jet 0 0 (g y)

variable [CompleteSpace Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
theorem inner [CompleteSpace Z] (e : Bool) (he : B'.rate = D.u) (hv : D.t = 0 → ∀ y ∈ J,B'.val y ∈ (half e b).region ∧ 1 ≤ ‖B'.val y‖)
    (hs : 0 < s) (hs' : s ≤ 1) (ha : 0 ≤ a) (ho : IsOpen J')
    (hu : AnalyticOnNhd ℂ u J) (hk : ∀ y∈J,‖u y‖ ≤ 2) (hg : AnalyticOnNhd ℂ g J) (hm : MapsTo g J J')
    (h : ∀ i,L.dep i → AnalyticOnNhd ℂ (bg i) J) (hp : P.Ready (s • D.gap))
    (hb : ∀ {A},P.SafeBook A → L.GapBuffer A) (hc : P.Ready (L.coeff D.t)) :
    P.Normal (D.read H B' e a u g bg) r.isLt.le (D.value H B' e g) := by
  let X := D.power P hs h hp hu
  have hx : X.j < r := D.first.choose_spec.1
  have hr : L.child r ≤ max X.j D.t := D.first.choose_spec.2.2
  have hy w : X.value w = D.ratio bg s w*u w.2 := D.power_eq P hs h hp hu w
  have hlarge (y) (hy : y ∈ J) : D.u ≤ 2*‖B'.val y‖ := by rw [← he]; linarith [B'.lower hy]
  by_cases ht : D.t = 0
  · have hr' : L.child r ≤ X.j := hr.trans (max_le le_rfl (by rw [ht]; exact Fin.zero_le _))
    have hf : X.Proportion r D.v s (B'.val ∘ Prod.snd) :=
      D.proportion P hs h hp hu hs' hk (F:=B'.val ∘ Prod.snd) (fun w _ hw => by
        simpa only [clock,ht,↓reduceIte,norm_one,mul_one,Function.comp_apply] using hlarge w.2 hw)
    have hi := inner_static H X D.high hx D.large ha hs.le hs' hg hm ho (h _ D.high) hr' e B'.val B'.analytic (hv ht) hf
    have hu : D.value H B' e g = fun y => H.fn e 0 (B'.val y,g y) := funext fun y => by simp [value,ht]
    rw [hu]
    exact hi.congr (fun w _ => by simp only [read,tag,clock,ht,↓reduceIte,mul_one,hy])
  have hf : X.Proportion r D.v s (B'.arg D.t) :=
    D.proportion P hs h hp hu hs' hk fun w _ hw => by
      rw [clock,ite_eq_right ht,Carrier.arg,norm_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hlarge _ hw) (norm_nonneg _)
  have hi := inner_moving H X D.high hx D.large ha hs.le hs' hg hm ho (h _ D.high) hr D.lt (D.valid ht)
    hb hc (h _ (D.valid ht)) B' hf
  have hu : D.value H B' e g = H.jet 0 0 ∘ g := funext fun y => by simp [value,ht]
  rw [hu]
  exact hi.congr (fun w _ => by simp only [read,tag,clock,ht,↓reduceIte,Carrier.arg,hy])

end Pivots
end Canvas
end Hilbert16.Flags.Layout
