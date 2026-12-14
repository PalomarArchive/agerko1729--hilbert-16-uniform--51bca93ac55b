module

public import Hilbert16.Transfer.Matched.Read
public import Hilbert16.Transfer.Matched.Damped
public import Hilbert16.Transfer.Matched.Integral

@[expose] public section

/-! The two near-identity coordinates at the annular ordinary centre. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour.Focus
open Transfer.Sector.Annulus (Grid)
open Added
variable {m n : ℕ} {S : Profile m} {E : Profile n} {β : Amplitudes n}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {U : Added.Assigned S E β}
  {f : Phase (P × Amps m) (Amps n) → ℂ} {R : ℝ}
  {C : ℝ}
variable {α : Type*} {l : Filter α} {κ : α → ℝ} {x : α → Input (P × Amps m) n} {e : α → Bool} {a : α → ℂ}
  {e₀ : Bool} {q₀ : Option ℂ} {F : Added.Source U p f} {y : Ordinary P m n} {u : ℂ}
  (B : Focus l (fun i => (x i).2.2) e e₀ q₀ U.G.reach U.G.s)
  (D : Escapes l κ (fun i => (x i).2.2))
  (ht : ∀ᶠ i in l,Added.Regular F (e i) C R (κ i) (x i))
  (hy : Tendsto (fun i => Added.input (x i)) l (𝓝 y)) (hp : y∈F.J)
open Transfer.Sector.LogCircle (Near)
open Transfer.Sector.Annulus (box Scene)
include B hp

lemma centreH (out : Bool) (hu : ‖u‖<2) :
    ((y,0,1,u),if out then 0 else (q₀.getD 0)⁻¹,0) ∈ box F.J U.G := by
  refine ⟨⟨hp,by norm_num,by norm_num,by norm_num,hu⟩,mem_ball_zero_iff.mpr ?_,mem_ball_zero_iff.mpr ?_⟩
  · cases out
    · cases q₀ with
      | none => norm_num
      | some w =>
        change ‖w⁻¹‖ < 2
        rw [norm_inv]
        exact (inv_lt_one_of_one_lt₀ (B.fixed w rfl).2.1).trans (by norm_num)
    norm_num
  change ‖(0:ℂ)‖ < _
  rw [norm_zero]; linarith [Transfer.Sector.Annulus.spacious U.G]

include D ht hy

theorem term (out : Bool) {z : α → ℂ} (hz : Tendsto z l (𝓝 u)) (hu : ‖u‖<2) :
    Tendsto (fun i => mterm F (e i) (κ i) (x i) out 0 (z i)) l (𝓝 (cterm F e₀ q₀ y out 0 u)) := by
  have hv : ∀ᶠ i in l,Admissible (e i) C (x i).2.2 ∧ κ i ≤ 2*‖Q (x i).2.2‖ := ht.mono fun _ h => ⟨h.track,h.last⟩
  have ho : IsOpen (box F.J U.G) := (Transfer.Sector.Root.open_box F.scene.openJ).prod (isOpen_ball.prod isOpen_ball)
  have hi := B.inverse out (home_grows D.approach.grows hv)
  have hh := B.mread D hv U.G.pos U.G.small (F.scene.rows out 0) ho out
    (ht.mono (fun _ h => (h.point_home out (z:=0) (by simp)).side)) (B.centreH hp out hu)
    ((B.args out hy hz).prodMk_nhds (hi.prodMk_nhds (B.scaled_log out)))
  simp only [mterm,cterm,pow_zero,one_mul]
  exact hh

theorem nearH [l.NeBot] (out : Bool) : Near (cterm F e₀ q₀ y out 0) := by
  constructor
  · intro z hz
    have ho : IsOpen (box F.J U.G) := (Transfer.Sector.Root.open_box F.scene.openJ).prod (isOpen_ball.prod isOpen_ball)
    have hv := B.centreH hp out (u:=z) (by linarith)
    exact analyticAt_const.mul ((B.analytic (F.scene.rows out 0) ho hv out).comp_of_eq
      ((analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).prod analyticAt_const) rfl)
  intro z hz
  have hf := B.term D ht hy hp out (u:=z) tendsto_const_nhds (by linarith)
  refine le_of_tendsto ((hf.sub_const z).norm) ?_
  filter_upwards [ht,D.approach.windowH F 0] with i hi hw
  exact (hi.mstable out 0 hw.1 hw.2).initial.small z hz

theorem solH (hr : R ≤ F.D.r/8) (ha : ∀ᶠ i in l,‖a i‖ ≤ R) (hb : Tendsto a l (𝓝 u)) :
    Tendsto (fun i => msolH F (e i) (κ i) (x i) (a i) 0) l (𝓝 (csolH F e₀ q₀ y u 0)) := by
  by_cases hn : l=⊥
  · rw [hn]; exact tendsto_bot
  have : l.NeBot := ⟨hn⟩
  have h := B.nearH D ht hy hp true
  let b := fun i => a i/(F.D.r:ℂ)
  let c := u/(F.D.r:ℂ)
  have he : ‖c‖ ≤ 1/8 := Added.Regular.eighth F ((le_of_tendsto hb.norm ha).trans hr)
  have hu : ∀ᶠ i in l,Near (mterm F (e i) (κ i) (x i) true 0) ∧ ‖mterm F (e i) (κ i) (x i) false 0 (b i)‖ ≤ 1/6 := by
    filter_upwards [ht,D.approach.windowH F 0,ha] with i hi hw ha
    exact ⟨(hi.mstable true 0 hw.1 hw.2).initial,
      (hi.mstable false 0 hw.1 hw.2).initial.room (Added.Regular.eighth F (ha.trans hr))⟩
  have hh := (B.nearH D ht hy hp false).room he
  have hd := B.term D ht hy hp false (hb.div_const (F.D.r:ℂ)) (he.trans_lt (by norm_num))
  refine (h.limit hh hu hd (fun z hz => ?_)).const_mul (F.D.r:ℂ)
  have hv : Tendsto (Prod.fst : α × ℂ → α) (l ×ˢ 𝓝 z) l := tendsto_fst
  exact (B.comp hv).term (x:=x ∘ Prod.fst) (D.comp hv) (hv.eventually ht) (hy.comp hv) hp true tendsto_snd
    (by linarith [Transfer.Sector.LogCircle.rim_norm hz])

theorem annulus (hr : R ≤ F.D.r/8) (hb : ∀ᶠ i in l, (H C S E β f R).Safe (x i,a i) ∧ ‖a i‖ ≤ R)
    (ha : Tendsto a l (𝓝 u)) :
    Tendsto (fun i => (H C S E β f R).finish (x i,a i)) l (𝓝 (csolH F e₀ q₀ y u 0)) := by
  have he := (D.approach.annulus hr ht hb 0).zero (by simpa using U.G.pos)
  simp only [mtrH,mcoeffH,zero_add,Finset.sum_range_one,pow_zero,one_mul] at he
  exact limit_of_error he (B.solH D ht hy hp hr (hb.mono fun _ h => h.2) ha)

end Hilbert16.Interior.Contour.Focus

