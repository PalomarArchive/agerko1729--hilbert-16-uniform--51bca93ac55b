module

public import Hilbert16.Flags.Splice

@[expose] public section

/-! On every lower annulus the side is locally constant. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p) {i : Fin (n+1)}

def tag (x : β × ℂ) := decide (0 ≤ (T.Z 0 x).im)

def marker (σ : Bool) (x : β × ℂ) : ℂ := if T.tag x = σ then 1 else 0

variable [m.NeBot]

lemma tag_local (hi : i < Fin.last n) :
    ∀ᶠ x in T.points 0 (T.annulus i), ∀ᶠ z in 𝓝 x.2,T.tag (x.1,z) = T.tag x := by
  have h := ((T.annulus_zone i 0).trans (T.zone_le (Fin.zero_le i) 0)).trans (T.sectors 0 0)
  filter_upwards [T.here _ _,(T.Z_sign 0 0).filter_mono h,(T.Z_hol (le_rfl : (0 : Fin (n+1)) ≤ 0) 0).filter_mono h]
    with x hx hs ha
  have hn : (T.Z 0 x).im ≠ 0 := by
    intro he
    have hh := hx.1.2 _ hi
    rw [TestPath.breadth,hs.2.mp he,abs_zero,zero_mul] at hh
    norm_num at hh
  have hu : ContinuousAt (fun z => (T.Z 0 (x.1,z)).im) x.2 := Complex.continuous_im.continuousAt.comp ha.continuousAt
  rcases lt_or_gt_of_ne hn with hn|hn
  · filter_upwards [hu.tendsto.eventually (eventually_lt_nhds hn)] with z hz
    simp [tag,hz.not_ge,hn.not_ge]
  filter_upwards [hu.tendsto.eventually (eventually_gt_nhds hn)] with z hz
  simp [tag,hz.le,hn.le]

lemma marker_row (hi : i < Fin.last n) (σ : Bool) : T.RowRegular i (T.marker σ) := by
  apply Regular.row_of
  refine Regular.of_hol ?_ (Growth.bounded (C := 1) (.of_forall fun x => ?_))
  · filter_upwards [T.tag_local hi] with x hx
    refine (analyticAt_const (v := T.marker σ x)).congr ?_
    filter_upwards [hx] with z hz
    simp only [marker,sectionAt,hz]
  unfold marker
  split <;> simp

variable {T} {Y : Type} {ord : β × ℂ → Y} {V W : Point n Y → ℂ}

lemma RowRegular.switchRow (h : T.RowRegular i (T.eval ord V)) (k : T.RowRegular i (T.eval ord W))
    (hi : i < Fin.last n) : T.RowRegular i (T.eval ord (Tree.switchRow V W)) := by
  have he : T.eval ord (Tree.switchRow V W) =
      T.marker true * T.eval ord V + T.marker false * T.eval ord W := by
    funext x
    change (if T.tag x then _ else _) = _
    cases hv : T.tag x <;> simp [hv,marker,eval]
  rw [he]
  exact ((T.marker_row hi true).mul h).add ((T.marker_row hi false).mul k)

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma JointRow.switchRow (h : T.JointRow ord i V) (k : T.JointRow ord i W)
    (hi : i < Fin.last n) : T.JointRow ord i (Tree.switchRow V W) := by
  filter_upwards [h,k,T.tag_local hi] with x hx hy hz
  have hu : ∀ᶠ w : ℂ × Y in 𝓝 (x.2,ord x), T.tag (x.1,w.1) = T.tag x :=
    (continuous_fst.tendsto (x.2,ord x)).eventually hz
  cases he : T.tag x
  · refine hy.congr_of_eventuallyEq ?_
    filter_upwards [hu] with w hw
    change (if T.tag (x.1,w.1) then _ else _) = _
    simp only [hw,he,Bool.false_eq_true,↓reduceIte]; rfl
  refine hx.congr_of_eventuallyEq ?_
  filter_upwards [hu] with w hw
  change (if T.tag (x.1,w.1) then _ else _) = _
  simp only [hw,he,↓reduceIte]; rfl

theorem JointRows.splice {D E : Tree n Y q} {h : q ≤ n+1}
    (hd : T.JointRows ord D h) (he : T.JointRows ord E h) (hq : q ≤ n) :
    T.JointRows ord (D.splice E) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    exact ⟨hd.1.switchRow he.1 (show q < n from hq),fun t => ih (hd.2 t) (he.2 t) (by omega)⟩

end Hilbert16.Flags.Layout.Moving



