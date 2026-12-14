module

public import Hilbert16.Interior.SectorEdge

@[expose] public section

/-! # Turning an all-orders endpoint expansion into a two-sided flag family -/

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

variable (s : ℝ) (F : Contour.Site × Y → ℂ) (H : ℕ → Point n Y → ℂ)

def total (k : ℕ) (w : Point n Y) := ∑ j ∈ Finset.range (k+1),G.damp s w^j*H j w
def Bounds := ∀ {a : Filter (Point n Y)}, G.Edge a → ∀ (k : ℕ) {d : ℝ}, d < (k+1)*(D.v/2)*s →
  ∀ᶠ w in a,‖G.endpt F w - G.total s H k w‖ ≤ Real.exp (-d*speed r w)

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (P : L.Canvas bg J) (g : Y → ℂ)
def Terms := ∀ j,∃ U, P.Supports U r.isLt.le (j=0 ∧ True) g ∧ U =ᶠ[G.air] H j

variable {G s F H P g}
theorem Terms.scaled (h : G.Terms H P g) (s : ℝ) :
    G.Terms (fun j w => G.coefficient s j w.2*H j w) P g := by
  intro j
  obtain ⟨U,hU,he⟩ := h j
  by_cases hz : j=0
  · subst j
    exact ⟨U,hU,he.mono fun _ hw => by simp [coefficient,hw]⟩
  have hu : AnalyticOnNhd ℂ (G.coefficient s j) J := fun _ hy =>
    (analyticAt_const.mul (G.primary.analytic _ hy)).cexp.fun_pow j
  refine ⟨_,((P.ordinary hu r.isLt.le).produces.mul hU.produces).supports (fun h => hz h.1),?_⟩
  exact he.mono fun _ hw => congrArg (_ * ·) hw

theorem primary_support (hs : 0 < s) (hb : G.FitsBook P) (hF : G.Bounded F) (hK : ∀ i,r ≤ i → P.Frozen i (G.endpt F))
    (hl : G.Centre F g)
    (hH : G.Terms H P g) (he : G.Bounds s F H) :
    P.Normal (G.endpt F) r.isLt g := by
  choose U hU hu using hH.scaled s
  refine Approx.supports (G.head hs) ?_ (hF.valid hb le_rfl) (hK r le_rfl) (fun _ => hl.converges hb le_rfl) hU
  intro d N hd hn β m _ A B U' p T ord K h hA edge hc
  have hm := G.edge hc h (hb hA)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hd' : d < (k+1)*(D.v/2)*s := by
    simp only [charge,↓reduceIte,Nat.cast_succ] at hd
    linarith
  have hh := he hm k hd'
  have hv : ∀ᶠ w in G.air,G.total s H k w = partialRead (k+1) (G.charge s) U w := by
    filter_upwards [(eventually_all_finset (Finset.range (k+1))).mpr (fun j _ => hu j)] with w hw
    exact Finset.sum_congr rfl fun j hj => by rw [G.separate,hw _ hj,mul_assoc]
  refine ⟨0,?_⟩
  rw [eventually_map] at hh
  have hj := (G.motion h (hb hA)).eventually hv
  filter_upwards [hh,hj.filter_mono hc.zone] with x hh hj
  rw [hj] at hh
  rw [zero_sub,← neg_mul]; exact hh

theorem release (hs : 0 < s) (hb : G.FitsBook P) (hF : G.Bounded F) (hK : ∀ i,r ≤ i → P.Frozen i (G.endpt F))
    (hl : G.Centre F g)
    (hH : G.Terms H P g) (he : G.Bounds s F H) :
    ∃ E : Tree n Y (n+1), E.root = G.endpt F ∧ E.centerValue = g ∧ L.Family bg J E ∧ L.SideTree bg J E le_rfl ∧
      ∃ M,L.FreezingOnTree M bg J E le_rfl := by
  have hp := primary_support hs hb hF hK hl hH he
  have hv := climb hp (Fin.le_last _) (fun _ hj _ => hF.valid hb hj.le) (fun _ hj _ => hK _ hj.le) (fun _ hj _ _ => hl.converges hb hj.le)
  exact supports_outer hv (hF.valid hb (Fin.le_last _)) (hK _ (Fin.le_last _)) (fun _ ha => hF.outer (hb ha))

end Gauge
end Canvas
end Hilbert16.Flags.Layout
