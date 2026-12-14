module

public import Hilbert16.Interior.SectorPassage
public import Hilbert16.Interior.SectorUniformG
public import Hilbert16.Interior.ContourRestricted
public import Hilbert16.Interior.LinkActionSupplyG

@[expose] public section

/-! # Real additive transfers with separated simple-root clocks -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Flags.Layout.Canvas
variable {Q X : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup X] [NormedSpace ℂ X] {p : Q} {x : X} {m n : ℕ}
  {S : Profile m} {E : Profile n} {up : Bool} {β : Amplitudes n} {d R b A : ℝ}
variable {U : Transfer.Sector.Root.Mesh (Fin n)} {φ : Contour.Phase X (Contour.Amps n) → ℂ}
    (F : Transfer.Sector.Root.Source U x φ)

def realBoxG (E : Profile n) (d : ℝ) : Set (Context X n) :=
  {v | Available x d v ∧ Gauge.NearG F E d (v.1,v.2.1,v.2.2.1) v.2.2.2}

lemma boxG_mem (hd : 0 < d) : realBoxG F E d ∈ 𝓝 (x,0,0) := by
  let y : Context X n := (x,0,0)
  have hs : ContinuousAt (fun v : Context X n => (v.1,v.2.1,v.2.2.1)) y := by fun_prop
  have hw : ContinuousAt (fun v : Context X n => ‖v.2.1‖*Contour.widthG E) y := by fun_prop
  filter_upwards [available hd,hs.eventually (ball_mem_nhds _ F.D.room),
    hw.tendsto.eventually_le_const (show ‖y.2.1‖*Contour.widthG E < F.T.span by simpa [y] using F.T.span_pos)] with v hv hm hw
  exact ⟨hv,hm,hw,hv.param,hv.amp,hv.state⟩

theorem actionsG [CompleteSpace X] (hm : Contour.Assigned E up U) (hb : 8 ≤ b) (hc : 0 < A)
    (hr : R ≤ F.D.r/8) (hd : d ≤ R) (hF : Contour.Transfers (Contour.G A E up φ R) A b d x) :
    Actions (Contour.G A E up φ R) b (realBoxG F E d) := by
  intro α l f t L Y _ _ _ _ _ bg J r V D G ξ z y ht hξ hz hB hj
  exact ⟨_,G.uniformG F hm hb hc ht hr hd hF hξ hz (fun _ h => (hB _ h).2) hj⟩

theorem beyondG {f : KernelArg Q n → ℝ} (up : Bool) (he : Bridge.listed E)
    (hf : AnalyticAt ℝ f (p,0,0)) : BeyondG E up f p := by
  let D := coordinates Q
  let φ := (param D n).extension f
  obtain ⟨hφ,R,hR,hg⟩ := Contour.agrees D hf
  obtain ⟨U,hu⟩ := Contour.assigned up he
  obtain ⟨F⟩ := Transfer.Sector.Root.exists_source U hφ
  obtain ⟨K⟩ := Contour.kernel hφ
  let B := min K.r (F.D.r/8)
  have hB : 0 < B := lt_min K.pos (by linarith [F.D.pos])
  have h₁ : B ≤ F.D.r/8 := min_le_right _ _
  let S := K.restrict hB (min_le_left _ _)
  obtain ⟨d,hd,hr,hF⟩ := Contour.transferG E up S 1 8
  refine beyond_of_actions D (Contour.G 1 E up φ B) (d:=d) (a:=8) (U:=realBoxG F E d)
    one_pos (by norm_num) (lt_min hR hB) (boxG_mem F hd) (fun _ h => h.1)
    (actionsG F hu le_rfl one_pos h₁ hr.le hF) hF ?_ (fun h => h.path.valid)
  intro r x hr hy hx hs ht
  exact Contour.matchG D hx (hr.trans (min_le_left _ _)) hg (small_args.mp hy).1
    (hr.trans (min_le_right _ _)) hs ht

end Hilbert16.Interior.Links.Action
