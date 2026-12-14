module

public import Hilbert16.Interior.SectorPassage
public import Hilbert16.Interior.SectorUniformH
public import Hilbert16.Interior.ContourRestricted
public import Hilbert16.Interior.LinkActionSupplyH

@[expose] public section

/-! # Real additive transfers with separated annular clocks -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Flags.Layout.Canvas
variable {Q X : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup X] [NormedSpace ℂ X] {p : Q} {x : X} {m n : ℕ}
  {S : Profile m} {E : Profile n} {up : Bool} {β : Amplitudes n} {d R b A : ℝ}
variable {U : Contour.Added.Assigned S E β} {φ : Contour.Phase (X × Contour.Amps m) (Contour.Amps n) → ℂ}
    (F : Contour.Added.Source U x φ)

def combineH (v : Context (X × Contour.Amps m) n) : Contour.Added.Ordinary X m n :=
  (v.1.1,Sum.elim v.1.2 v.2.1,v.2.2.1)

def realBoxH (d : ℝ) : Set (Context (X × Contour.Amps m) n) :=
  {v | Available (x,0) d v ∧ Gauge.NearH F d (combineH v) v.2.2.2}

lemma boxH_mem (hd : 0 < d) : realBoxH F d ∈ 𝓝 ((x,0),0,0) := by
  let y : Context (X × Contour.Amps m) n := ((x,0),0,0)
  have hk : combineH y = (x,0,0) := by
    have ht : Sum.elim (0:Contour.Amps m) (0:Contour.Amps n) = 0 := funext fun i => by cases i <;> rfl
    simp [combineH,y,ht]
  have hs : ContinuousAt combineH y := by
    have hu : ContinuousAt (fun v : Context (X × Contour.Amps m) n => Sum.elim v.1.2 v.2.1) y := by
      refine continuousAt_pi.mpr fun i => ?_
      cases i with
      | inl i => exact (continuous_apply i).continuousAt.comp continuousAt_fst.snd
      | inr i => exact (continuous_apply i).continuousAt.comp continuousAt_snd.fst
    exact continuousAt_fst.fst.prodMk (hu.prodMk continuousAt_snd.snd.fst)
  have hm : ∀ᶠ v in 𝓝 y,combineH v∈F.J := hs.eventually (by rw [hk]; exact ball_mem_nhds _ F.D.room)
  have ha : ContinuousAt (fun v : Context (X × Contour.Amps m) n => ‖v.1.2‖*Contour.widthG S) y := by fun_prop
  have hw : ContinuousAt (fun v : Context (X × Contour.Amps m) n => ‖v.2.1‖*Contour.widthH β) y := by fun_prop
  filter_upwards [available hd,hm,ha.tendsto.eventually_le_const (show ‖y.1.2‖*Contour.widthG S < F.T.span by simpa [y] using F.T.span_pos),
    hw.tendsto.eventually_le_const (show ‖y.2.1‖*Contour.widthH β < F.T.span by simpa [y] using F.T.span_pos)] with v hv hm ha hw
  exact ⟨hv,hm,ha,hw,hv.param,hv.amp,hv.state⟩

theorem actionsH [CompleteSpace X] (hm : Contour.Margin E β A b) (hk : 1+2*U.G.s*U.G.K ≤ U.G.s*A)
    (hb : 8*max 1 U.G.reach ≤ b) (hc : 0 < A) (hr : R ≤ F.D.r/8) (hd : d ≤ R)
    (hF : Contour.Transfers (Contour.H A S E β φ R) A b d (x,0)) :
    Actions (Contour.H A S E β φ R) b (realBoxH F d) := by
  intro α l f t L Y _ _ _ _ _ bg J r V D G ξ z y ht hξ hz hB hj
  exact ⟨_,G.uniformH F hm hk hb hc ht hr hd hF hξ hz (fun _ h => (hB _ h).2) hj⟩

lemma marginH (U : Contour.Added.Assigned S E β) :
    ∃ A>0,∃ b,Contour.Margin E β A b ∧ 1+2*U.G.s*U.G.K ≤ U.G.s*A ∧ 8*max 1 U.G.reach ≤ b := by
  obtain ⟨C,hC,b,_,hm⟩ := Contour.margin E β
  let A := max C ((1+2*U.G.s*U.G.K)/U.G.s)
  let B := max b (8*max 1 U.G.reach)
  have hk : 1+2*U.G.s*U.G.K ≤ U.G.s*A := by rw [mul_comm U.G.s,← div_le_iff₀ U.G.pos]; exact le_max_right _ _
  have hu : Contour.Margin E β A b := ⟨fun i => (hm.price i).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg (by norm_num) (E.positive i).le)),hm.rate⟩
  exact ⟨A,hC.trans_le (le_max_left _ _),B,hu.increase E β (le_max_left _ _),hk,le_max_right _ _⟩

set_option maxHeartbeats 800000 in
theorem beyondH {f : KernelArg (Q × Amplitudes m) n → ℝ} (hs : Bridge.listed S) (he : Bridge.listed E)
    (hb : ∀ i,Bridge.rational (β i)) (hf : AnalyticAt ℝ f ((p,0),0,0)) : BeyondH S E β f p := by
  let D := coordinates Q
  let D' := D.prod (Contour.amps m)
  let φ := (param D' n).extension f
  have hp : D'.toC (p,0) = (D.toC p,0) := by change (D.toC p,(Contour.amps m).toC 0) = _; simp
  obtain ⟨hφ,R,hR,hg⟩ := Contour.agrees D' hf
  rw [hp] at hφ
  obtain ⟨U⟩ := Contour.Added.assigned hs he hb
  obtain ⟨F⟩ := Contour.Added.exists_source U hφ
  obtain ⟨K⟩ := Contour.kernel hφ
  let B := min K.r (F.D.r/8)
  have hB : 0 < B := lt_min K.pos (by linarith [F.D.pos])
  have h₁ : B ≤ F.D.r/8 := min_le_right _ _
  let T := K.restrict hB (min_le_left _ _)
  obtain ⟨A,hA,b,hm,hk,hb⟩ := marginH U
  obtain ⟨d,hd,hr,hF⟩ := Contour.transferH E S β T hm
  have ha : 1 ≤ b := by linarith [le_max_left 1 U.G.reach]
  refine beyond_of_actions D' (Contour.H A S E β φ B) (d:=d) (U:=realBoxH F d)
    hA ha (lt_min hR hB) (by rw [hp]; exact boxH_mem F hd) (by rw [hp]; exact fun _ h => h.1)
    (actionsH F hm hk hb hA h₁ hr.le hF) (by rw [hp]; exact hF) ?_ (fun h => h.path.valid)
  intro r x hr hy hx hs ht
  have hv := (small_args.mp hy).1
  rw [Prod.dist_eq,max_le_iff] at hv
  exact Contour.matchH D hx (hr.trans (min_le_left _ _)) hg hv.1 (hr.trans (min_le_right _ _)) hs ht

end Hilbert16.Interior.Links.Action
