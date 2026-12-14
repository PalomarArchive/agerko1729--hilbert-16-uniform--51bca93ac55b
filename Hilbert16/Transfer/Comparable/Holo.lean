module

public import Hilbert16.Transfer.Comparable.Row
public import Hilbert16.Transfer.Comparable.Centered

@[expose] public section

/-! Holomorphic endpoint and ordinary parameter jets on test bands. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Comparable
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I} 
  {F : Cluster.Family M J} (P : Comparable V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

lemma Q_ne {x : Point n Y} (hh : P.R.Zone (P.slope x) (P.Q x)) : P.Q x ≠ 0 := by
  intro he
  have hv := hh.1
  simp [he] at hv

lemma hol {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {u : X → Point n Y} {x : X} (hy : (u x).2 ∈ J) (hh : P.R.Zone (P.slope (u x)) (P.Q (u x)))
    (hz : ∀ j ≤ r, AnalyticAt ℂ (fun x => (u x).1 j) x) (ho : AnalyticAt ℂ (fun x => (u x).2) x) :
    AnalyticAt ℂ (fun x => P.value (u x)) x := by
  have hl (D : V.Clock) : AnalyticAt ℂ (fun x => D.low r (u x)) x :=
    (Finset.analyticAt_fun_sum _ (fun j hj =>
      analyticAt_const.mul (hz _ (Finset.mem_Iio.mp hj).le))).add ((D.analytic _ hy).comp_of_eq ho rfl)
  have hq : AnalyticAt ℂ (fun x => P.Q (u x)) x := (analyticAt_const.mul (hz r le_rfl)).add (hl P.D)
  exact (P.admits.endpoint hh hy).1.comp_of_eq ((((hl P.E).div hq (P.Q_ne hh)).prod hq).prod ho) rfl

variable (h : T.Inputs bg J K ord) (hs : P.Safe A)
include h hs

lemma analytic : ∀ᶠ x in T.points 0 (T.zone r), AnalyticAt ℂ P.value (T.point ord x) := by
  filter_upwards [(h.band.higher (Fin.zero_le r)).mem,P.region h hs] with x hx hv
  exact P.hol (u := id) (h.subset hx) hv (fun j _ =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n+1) => ℂ) j).analyticAt _).comp analyticAt_fst)
    analyticAt_snd

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [m.NeBot] h hs in
private lemma paths : ∀ᶠ x in T.points 0 (T.zone r), ∀ j ≤ r,
    AnalyticAt ℂ (Moving.sectionAt x.1 (T.Z j)) x.2 :=
  eventually_all.mpr fun _j => eventually_all.mpr fun hj => (T.Z_hol hj 0).filter_mono (T.sectors 0 r)

theorem regular (hr : r ≤ i) : T.Regular i 0 (T.zone i) (T.eval ord P.value) := by
  have ho := h.band.higher (Fin.zero_le r)
  have hh : ∀ᶠ x in T.points 0 (T.zone r),
      AnalyticAt ℂ (Moving.sectionAt x.1 (T.eval ord P.value)) x.2 ∧
      ‖T.eval ord P.value x‖ ≤ ∑' w, F.B.weightOf w := by
    filter_upwards [ho.mem,ho.hol,P.region h hs,paths (T := T) (r := r)] with x hx hu hv hz
    exact ⟨P.hol (u := fun z => T.point ord (x.1,z)) (h.subset hx) hv hz hu,(P.admits.endpoint hv (h.subset hx)).2⟩
  have ht := hh.filter_mono (T.zone_le hr 0)
  exact .of_hol (ht.mono fun _ h => h.1) (.bounded (ht.mono fun _ h => h.2))

theorem joint [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (hr : r ≤ i) : T.Joint ord i P.value := by
  refine Eventually.filter_mono (T.zone_le hr 0) ?_
  filter_upwards [(h.band.higher (Fin.zero_le r)).mem,P.region h hs,paths (T := T) (r := r)] with x hx hv hz
  have ha : AnalyticAt ℂ (T.loose P.value x.1) (x.2,ord x) := P.hol
    (u := fun y : ℂ × Y => (fun j => T.Z j (x.1,y.1), y.2))
    (h.subset hx) hv (fun j hj => (hz j hj).comp_of_eq analyticAt_fst rfl) analyticAt_snd
  exact ha.restrictScalars.contDiffAt

end Comparable
end Hilbert16.Flags.Layout

