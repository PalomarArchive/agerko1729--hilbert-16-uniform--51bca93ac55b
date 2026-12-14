module

public import Hilbert16.Interior.SectorFill

@[expose] public section

/-! # Assignment of clock units and effective amplitudes to the endpoint rows -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : Point n Y → ℂ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

open Function Metric
variable {X : Type} {S : Set X} {q : ℕ} {hq : q ≤ n+1} {a : Filter (Point n Y)}
    [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {W : Point n Y → ℂ} {g h : Y → ℂ}

open Sector
variable [CompleteSpace Y] {I : Type} [Fintype I] (D : Disc I)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {J' : Set Z}
    {b s δ ρ u : ℝ} (H : Row J' b s)

namespace Disc.Fill
variable {P D} (F : D.Fill P a r.isLt.le) (B' : Pivots L r) (R : Carrier (J ×ˢ D.closed))
    (ho : IsOpen J') {G : Y × (I → ℂ) → Z}
    (hg : AnalyticOnNhd ℂ G (J ×ˢ D.closed)) (hm : MapsTo G (J ×ˢ D.closed) J')
    (hb : ∀ i,L.dep i → AnalyticOnNhd ℂ (bg i) J) (hc : B'.Book P s)
include ho hg hm hb hc

set_option maxHeartbeats 500000 in
theorem inner [l.NeBot] [CompleteSpace Z] (e : Bool) (he : R.rate = B'.u) (ht : B'.t = 0 → 4*max 1 b < B'.u)
    (hs : 0 < s) (hs' : s ≤ 1) (hu : 0 ≤ u) {X : Y × (I → ℂ) → ℂ}
    (hx : AnalyticOnNhd ℂ X (J ×ˢ D.closed)) (hX : ∀ y ∈ J ×ˢ D.closed,‖X y‖ ≤ 2)
    (hE : ∀ᶠ w in a,B'.entry e b w) :
    P.Track a (fun w => H.read (B'.tag e w) (B'.v*‖w.1 r‖-u) (R.val (F.point w).2*B'.clock w)
      (B'.ratio bg s w * X (F.point w).2) (G (F.point w).2)) r.isLt.le (B'.value H R e G ∘ F.centre) := by
  have h := B'.inner (P.over D.closed) H R e he (fun hh y hy => B'.bounded_sector e (ht hh) R he hy)
    hs hs' hu ho hx hX hg hm (fun i hi y hy => (hb i hi _ hy.1).comp analyticAt_fst)
    (hc.over D.closed).slow hc.gap (hc.coeff _)
  have hh : (P.over D.closed).Normal (B'.read H R e u X G (fun j => bg j ∘ Prod.fst)) r.isLt.le (B'.value H R e G) := h
  let W := B'.read H R e u X G (fun j => bg j ∘ Prod.fst)
  have hW (w : Point n Y) (x : I → ℂ) : W (attach w x) = H.read (B'.tag e w)
      (B'.v*‖w.1 r‖-u) (R.val (w.2,x)*B'.clock w) (B'.ratio bg s w*X (w.2,x)) (G (w.2,x)) := by
    simp only [W,Pivots.read,Pivots.tag,Pivots.clock,Pivots.ratio,Pivots.height,Pivots.level,Pivots.base,linear,Tree.sign,attach,comp_apply]
  have hv : P.Track a (W ∘ F.point) r.isLt.le (B'.value H R e G ∘ F.centre) → _ :=
    fun h => h.congr (.of_forall fun w => hW w (F.E w))
  refine hv (F.apply hh ?_)
  filter_upwards [hE,F.mem] with w hw hw' x hx'
  have hy : (w.2,x) ∈ J ×ˢ D.closed := ⟨hw'.1,hx'⟩
  have hf : AnalyticAt ℂ (fun x => (w.2,x)) x := analyticAt_const.prod analyticAt_id
  have hk := (R.analytic _ hy).comp_of_eq hf rfl
  have hl := (hx _ hy).comp_of_eq hf rfl
  have hm' := (hg _ hy).comp_of_eq hf rfl
  have hZ := B'.sector hw (he ▸ R.near (w.2,x) hy)
  simp only [comp_def,hW]
  refine cutoff_analytic (W:=fun j t => (B'.ratio bg s w*X (w.2,t))^j *
    H.fn (B'.tag e w) j (R.val (w.2,t)*B'.clock w,G (w.2,t))) _ fun j => ?_
  exact ((analyticAt_const.mul hl).fun_pow j).mul ((H.hol _ _ _ ⟨hZ,hm hy⟩).comp_of_eq
    ((hk.mul analyticAt_const).prod hm') rfl)

set_option maxHeartbeats 1000000 in
theorem outer [CompleteSpace Z] (hd : 0 < δ) (hδ : R.base H.A*δ ≤ 1/4) :
    P.Track a (fun w => Relative.approx (δ*‖w.1 r‖) H.column
      ((R.val (F.point w).2*w.1 r)⁻¹,1,G (F.point w).2))
      r.isLt.le (fun y => H.column 0 (1,G (F.centre y))) := by
  let U := fun y => ((1:ℂ),G y)
  have hu : AnalyticOnNhd ℂ U (J ×ˢ D.closed) := fun _ hy => analyticAt_const.prod (hg _ hy)
  have hh : MapsTo U (J ×ˢ D.closed) (ball 0 8 ×ˢ J') := fun _ hy =>
    ⟨mem_ball_zero_iff.mpr (by norm_num [U]),hm hy⟩
  have h := R.supported (P.over D.closed) (H.data ho) hu hh B'.high (hc.coeff _)
    (fun _ hy => (hb _ B'.high _ hy.1).comp analyticAt_fst) hd hδ (isOpen_ball.prod ho)
  have he : ∀ᶠ w in a,AnalyticOnNhd ℂ (smooth r δ (R.scaled H.column U) ∘ attach w) D.closed := by
    filter_upwards [F.mem] with w hw x hx
    have hi (j) := (R.data (H.data ho) hu hh).hol j (w.2,x) ⟨hw.1,hx⟩
    exact cutoff_analytic (W:=fun j x => R.scaled H.column U j (w.2,x)*(w.1 r)⁻¹^j) (δ*‖w.1 r‖)
      (fun j => ((hi j).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).mul analyticAt_const)
  have hw : P.Track a ((smooth r δ (R.scaled H.column U)) ∘ F.point) r.isLt.le (fun y => H.column 0 (1,G (F.centre y))) := F.apply h he
  refine hw.congr (.of_forall fun w => ?_)
  rw [comp_apply,R.smooth_eq]
  rfl

end Disc.Fill
end Canvas
end Hilbert16.Flags.Layout
