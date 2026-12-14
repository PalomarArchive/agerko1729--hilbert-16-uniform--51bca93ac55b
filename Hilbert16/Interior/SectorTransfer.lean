module

public import Hilbert16.Interior.SectorMotion
public import Hilbert16.Interior.SectorSite

@[expose] public section

/-! # Holomorphic endpoints of both additive transfers on every upper band -/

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

def endpt (F : Contour.Site × Y → ℂ) (w : Point n Y) := F (G.site w,w.2)
def Bounded (F : Contour.Site × Y → ℂ) :=
  ∃ M : ℝ,∀ᶠ w in G.air,AnalyticAt ℂ F (G.site w,w.2) ∧ ‖G.endpt F w‖ ≤ M

theorem analytic {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {u : X → Point n Y} {x : X} (hy : (u x).2∈J)
    (hu : ∀ j ≤ r,AnalyticAt ℂ (fun x => (u x).1 j) x) (hv : AnalyticAt ℂ (fun x => (u x).2) x) :
    AnalyticAt ℂ (fun x => (G.site (u x),(u x).2)) x := by
  have hh (D : V.Clock) (j) (hj : j ≤ r) (ρ : ℝ) : AnalyticAt ℂ (fun x => D.high j ρ (u x)) x := by
    have hm : AnalyticAt ℂ (fun x => D.low j (u x)) x :=
      (Finset.analyticAt_fun_sum _ (fun _ ht => analyticAt_const.mul (hu _ ((Finset.mem_Iio.mp ht).le.trans hj)))).add
        ((D.analytic _ hy).comp_of_eq hv rfl)
    exact (analyticAt_const.mul (hu _ hj)).add hm
  have hq : AnalyticAt ℂ (fun x => G.q (u x)) x := by
    unfold q
    split
    · exact (G.secondary.analytic _ hy).comp_of_eq hv rfl
    exact hh _ _ D.lt.le _
  exact (hq.prod ((hh _ _ le_rfl _).prod ((G.hol _ hy).comp_of_eq hv rfl))).prod hv

variable {G} {F : Contour.Site × Y → ℂ}
theorem Bounded.outer (h : G.Bounded F) (hA : G.Buffered A) : L.OuterAll A bg J (G.endpt F) := by
  obtain ⟨M,hM⟩ := h
  intro β m _ B U p T ord K h
  have ht := (G.motion h hA).mono_left (T.zone_le (Fin.le_last _) 0)
  filter_upwards [ht.eventually hM,ht.eventually G.flight.plane] with x hx hy
  exact hx.1.comp_of_eq (G.analytic (u:=id) hy.ord
    (fun j _ => analyticAt_pi_iff.mp analyticAt_fst j) analyticAt_snd) rfl

def FitsBook (G : Gauge D V) (P : L.Canvas bg J) := ∀ {A},P.SafeBook A → G.Buffered A

theorem Bounded.valid [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (h : G.Bounded F) (hb : G.FitsBook P) (hi : r ≤ i) :
    P.Valid i (G.endpt F) := by
  apply Local.valid
  obtain ⟨M,hM⟩ := h
  intro β m _ A B U p T ord K h hA
  refine ⟨M,?_⟩
  have he := (T.annulus_zone i 0).trans (T.zone_le hi 0)
  have ht := (G.motion h (hb hA)).mono_left he
  have hz : ∀ᶠ x in T.points 0 (T.sector r),∀ j ≤ r,AnalyticAt ℂ (Moving.sectionAt x.1 (T.Z j)) x.2 :=
    eventually_all.mpr fun _ => eventually_all.mpr fun hj => T.Z_hol hj 0
  filter_upwards [ht.eventually hM,ht.eventually G.flight.plane,hz.filter_mono (he.trans (T.sectors 0 r))] with x hx hy hz
  exact ⟨hx.1.comp_of_eq (G.analytic (u:=fun y : ℂ × Y => (fun j => T.Z j (x.1,y.1),y.2))
    hy.ord (fun j hj => (hz j hj).comp_of_eq analyticAt_fst rfl) analyticAt_snd) rfl,hx.2⟩

def Centre (G : Gauge D V) (F : Contour.Site × Y → ℂ) (g : Y → ℂ) :=
  ∀ a ≤ G.air,∀ y ∈ J,Tendsto Prod.snd a (𝓝 y) → Tendsto (G.endpt F) a (𝓝 (g y))

theorem Centre.converges {g : Y → ℂ} (h : G.Centre F g) (hb : G.FitsBook P) (hi : r ≤ i) :
    P.Converges i (G.endpt F) g := by
  intro β m _ A B U p T ord K hT hA l hl y hy ho
  have he := (G.motion hT (hb hA)).mono_left (hl.trans ((T.annulus_zone i 0).trans (T.zone_le hi 0)))
  exact tendsto_map'_iff.mp (h _ he y (hT.subset hy) (tendsto_map'_iff.mpr ho))

end Gauge
end Canvas
end Hilbert16.Flags.Layout
