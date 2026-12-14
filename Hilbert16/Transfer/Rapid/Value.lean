module

public import Hilbert16.Transfer.Rapid.Hold

@[expose] public section

/-! Joint regularity and limits for the analytic endpoint in
the fast damping regime. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t : Fin (n+1)}

open Moving
variable {q : Fin (n+1)} {a b : ℕ}

open Cluster.Rapid
variable {I' : Type*} {M' : Cluster.Letters I'} {F' : Cluster.Family M' J}
  {C D : ℝ}

def rapidValue (_S : Scheme F' P.R.ω) (x : Point n Y) := F'.endpt ((P.Q x/P.W x,P.W x),x.2)

variable (S : Scheme F' P.R.ω)

lemma rapid_bound {x : Point n Y} {u : ℝ} (hz : Zone F'.A u (P.slope x)⁻¹ (P.W x)) (hy : x.2 ∈ J) :
    ‖P.rapidValue S x‖ ≤ ∑' w,F'.B.weightOf w := by
  rw [slope,inv_div] at hz
  exact (S.endpoint hz hy).2

lemma rapid_hol {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {t : ℝ}
    {u : X → Point n Y} {x : X} (hy : (u x).2 ∈ J) (hh : Zone F'.A t (P.slope (u x))⁻¹ (P.W (u x)))
    (hz : ∀ j ≤ r, AnalyticAt ℂ (fun x => (u x).1 j) x) (ho : AnalyticAt ℂ (fun x => (u x).2) x) :
    AnalyticAt ℂ (fun x => (P.rapidValue S) (u x)) x := by
  have hl (D : V.Clock) (s) (hs : s ≤ r) (ρ : ℝ) : AnalyticAt ℂ (fun x => D.high s ρ (u x)) x :=
    (analyticAt_const.mul (hz s hs)).add ((Finset.analyticAt_fun_sum _ (fun j hj =>
      analyticAt_const.mul (hz _ ((Finset.mem_Iio.mp hj).le.trans hs)))).add ((D.analytic _ hy).comp_of_eq ho rfl))
  have he : P.W (u x) ≠ 0 := by
    intro he
    have ht := hh.1.trans hh.2.2.1
    simp [he] at ht
  have hw := hl P.E P.s P.lt.le P.σ
  have hq := hl P.D r le_rfl P.ρ
  have he' : P.Q (u x) / P.W (u x) = (P.slope (u x))⁻¹ := (inv_div _ _).symm
  rw [← he'] at hh
  exact (S.endpoint hh hy).1.comp_of_eq (((hq.div hw he).prod hw).prod ho) rfl

variable (h : T.Inputs bg J K ord) (hs : P.Safe A)
include h hs

lemma rapid_analytic : ∀ᶠ x in T.points 0 (T.zone r), AnalyticAt ℂ (P.rapidValue S) (T.point ord x) := by
  filter_upwards [(h.band.higher (Fin.zero_le r)).mem,P.rapid_zone h hs F'.B.pos] with x hx hv
  exact P.rapid_hol S (u := id) (h.subset hx) hv.choose_spec (fun j _ =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n+1) => ℂ) j).analyticAt _).comp analyticAt_fst)
    analyticAt_snd

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [m.NeBot] h hs in
private lemma paths : ∀ᶠ x in T.points 0 (T.zone r), ∀ j ≤ r,
    AnalyticAt ℂ (Moving.sectionAt x.1 (T.Z j)) x.2 :=
  eventually_all.mpr fun _j => eventually_all.mpr fun hj => (T.Z_hol hj 0).filter_mono (T.sectors 0 r)

theorem rapid_regular (hr : r ≤ i) : T.Regular i 0 (T.zone i) (T.eval ord (P.rapidValue S)) := by
  have ho := h.band.higher (Fin.zero_le r)
  have hh : ∀ᶠ x in T.points 0 (T.zone r),
      AnalyticAt ℂ (Moving.sectionAt x.1 (T.eval ord (P.rapidValue S))) x.2 ∧
      ‖T.eval ord (P.rapidValue S) x‖ ≤ ∑' w, F'.B.weightOf w := by
    filter_upwards [ho.mem,ho.hol,P.rapid_zone h hs F'.B.pos,paths (T := T) (r := r)] with x hx hu hv hz
    exact ⟨P.rapid_hol S (u := fun z => T.point ord (x.1,z)) (h.subset hx) hv.choose_spec hz hu,P.rapid_bound S hv.choose_spec (h.subset hx)⟩
  have ht := hh.filter_mono (T.zone_le hr 0)
  exact .of_hol (ht.mono fun _ h => h.1) (.bounded (ht.mono fun _ h => h.2))

theorem rapid_joint [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (hr : r ≤ i) : T.Joint ord i (P.rapidValue S) := by
  refine Eventually.filter_mono (T.zone_le hr 0) ?_
  filter_upwards [(h.band.higher (Fin.zero_le r)).mem,P.rapid_zone h hs F'.B.pos,paths (T := T) (r := r)] with x hx hv hz
  have ha : AnalyticAt ℂ (T.loose (P.rapidValue S) x.1) (x.2,ord x) := P.rapid_hol S
    (u := fun y : ℂ × Y => (fun j => T.Z j (x.1,y.1), y.2))
    (h.subset hx) hv.choose_spec (fun j hj => (hz j hj).comp_of_eq analyticAt_fst rfl) analyticAt_snd
  exact ha.restrictScalars.contDiffAt


omit h hs in
theorem rapid_valid [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (hi : r ≤ i) : P.Valid i (P.rapidValue S) := by
  intro β m _ A B U p T ord K h hs
  refine ⟨(P.rapid_regular S h hs.1.1 hi).row,(P.rapid_joint S h hs.1.1 hi).row,(PoleSmall.const (∑' w,F'.B.weightOf w)).mono ?_⟩
  refine Eventually.filter_mono ((T.annulus_zone _ _).trans (T.zone_le hi 0)) ?_
  filter_upwards [(h.band.higher (Fin.zero_le r)).mem,P.rapid_zone h hs.1.1 F'.B.pos] with x hy hv
  rw [abs_norm]
  exact (P.rapid_bound S hv.choose_spec (h.subset hy)).trans (le_abs_self _)

omit h hs in
theorem rapid_converges (hi : r ≤ i) : P.Converges i (P.rapidValue S) S.origin := by
  intro β m _ A B U p T ord K h hs k hk y hy ho
  have hl := (hk.trans (T.annulus_zone _ _)).trans (T.zone_le hi 0)
  have he := (P.diverges h hs.1.1).congr' ((P.rapid_mul h hs.1.1).mono fun _ he => congrArg Complex.re he.symm)
  have hz := S.limit (h.subset hy) ho ((P.small h).mono_left hl) ((P.delayed h hs.1.1).mono_left hl)
    ((P.rapid_strong h hs.1.1).filter_mono hl) (he.mono_left hl) ((P.rapid_zone h hs.1.1 F'.B.pos).filter_mono hl)
  refine hz.congr' (.of_forall fun x => ?_)
  simp only [eval,slope,inv_div]
  rfl

end SmallSlope
end Hilbert16.Flags.Layout
