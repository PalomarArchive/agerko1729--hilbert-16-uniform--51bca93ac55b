module

public import Hilbert16.Interior.SectorSlotBand
public import Hilbert16.Interior.SectorMotion

@[expose] public section

/-! # Separated action estimates with a passive compact parameter -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving Sector
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : L.View bg J r} {D : Pivots L r} {s : ℝ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

namespace Gauge
open Interior Function Metric
variable {P} (G : Gauge D V) {a : Filter (Point n Y)} {b C : ℝ}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (S : Set X)

theorem view (V : L.View bg J r) : L.View (fun i => bg i ∘ Prod.fst) (J ×ˢ S) r :=
  ⟨V.dep,fun _ _ hy => (V.analytic _ _ hy.1).comp analyticAt_fst⟩

def extend (c : V.Clock) : (view S V).Clock :=
  ⟨c.c,c.a ∘ Prod.fst,fun _ hy => (c.analytic _ hy.1).comp analyticAt_fst,c.dep⟩

def over : Gauge D (view S V) where
  primary := extend S G.primary
  secondary := extend S G.secondary
  delta := G.delta ∘ Prod.fst
  hol _ hy := (G.hol _ hy.1).comp analyticAt_fst
  small _ hy := G.small _ hy.1
  near h _ hy := G.near h _ hy.1

def drop (w : Point n (Y × X)) : Point n Y := (w.1,w.2.1)

omit [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma drops : Tendsto (drop (n:=n)) (thicken a S) a :=
  tendsto_def.mpr fun K h => thicken_iff.mpr ((show ∀ᶠ w in a,w∈K from h).mono fun _ hh _ _ => hh)

lemma len_drop (w : Point n (Y × X)) : (G.over S).len w = G.len (drop w) := rfl
lemma q_drop (w : Point n (Y × X)) : (G.over S).q w = G.q (drop w) := rfl
lemma inner_drop (w : Point n (Y × X)) : (G.over S).inner w = G.inner (drop w) := rfl
lemma plane_over {w : Point n Y} {t : X} (hw : G.Plane w) (ht : t∈S) :
    (G.over S).Plane (attach w t) := by
  refine ⟨⟨hw.ord,ht⟩,hw.right,hw.left,hw.signR,hw.signL,?_,?_,?_⟩
  · rw [len_drop]; exact hw.high
  · rw [q_drop]; exact hw.low
  simpa only [Pivots.height,Pivots.level,Pivots.base,Pivots.clock,linear,comp_apply,attach] using hw.eq

theorem flight_over (h : G.Flight a) : (G.over S).Flight (thicken a S) := by
  have hv := drops (a:=a) S
  have hl : (G.over S).len = G.len ∘ drop := funext (G.len_drop S)
  have hq : (G.over S).q = G.q ∘ drop := funext (G.q_drop S)
  have hi : (G.over S).inner = G.inner ∘ drop := funext (G.inner_drop S)
  constructor
  · exact thicken_iff.mpr (h.plane.mono fun _ hw _ ht => G.plane_over S hw ht)
  · rw [hi]; exact fun he => (h.lower he).comp hv
  · rw [hl]; exact h.upper.comp hv
  · rw [hq]; exact h.vanish.comp hv
  · exact fun he => (h.size he).comp hv
  rw [hl]; exact ⟨h.domain.large.comp hv,h.domain.cone.comp hv⟩

theorem air_over : thicken G.air S ≤ (G.over S).air := (G.flight_over S G.flight).le

theorem site_over (w : Point n Y) (x : X) : (G.over S).site (attach w x) = G.site w := rfl
theorem centre_over (w : Y) (x : X) : (G.over S).centre (w,x) = G.centre w := rfl

end Gauge
end Canvas
end Hilbert16.Flags.Layout
