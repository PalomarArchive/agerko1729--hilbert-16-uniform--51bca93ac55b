module

public import Hilbert16.Interior.SectorReach

@[expose] public section

/-! # The common inverse series with a generated slow amplitude -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving Sector
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : Point n Y → ℂ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {J' : Set Z} {g : Y → Z}
    {b s δ ρ a : ℝ} (H : Row J' b s)

open Metric Function
variable {P}
theorem cutoff_analytic {W : ℕ → Y → ℂ} {y : Y} (u : ℝ) (h : ∀ j,AnalyticAt ℂ (W j) y) :
    AnalyticAt ℂ (fun y => Gevrey.truncate u (fun j => W j y)) y := by
  unfold Gevrey.truncate Gevrey.sum Gevrey.enabled
  exact Finset.analyticAt_fun_sum _ (fun j _ => analyticAt_const.mul (h j))

namespace Carrier
variable (D : Carrier J)
def over (S : Set Z) : Carrier (J ×ˢ S) where
  val := D.val ∘ Prod.fst
  rate := D.rate
  pos := D.pos
  analytic := fun _ hw => (D.analytic _ hw.1).comp analyticAt_fst
  near := fun _ hw => D.near _ hw.1

def column (g : Y → Z) (t : Fin (n+1)) (δ : ℝ) (w : Point n Y) (u : ℂ) :=
  Relative.approx (δ*‖w.1 t‖) H.column ((D.arg t w)⁻¹,u,g w.2)

lemma column_analytic (ho : IsOpen J') {w : Point n Y} (hy : g w.2 ∈ J') :
    AnalyticOnNhd ℂ (D.column H g t δ w) (closedBall 0 1) := by
  intro x hx
  have hx : x ∈ ball 0 8 := closedBall_subset_ball (by norm_num) hx
  exact cutoff_analytic (W:=fun j x => H.column j (x,g w.2)*(D.arg t w)⁻¹^j) _ fun j =>
    ((H.column_hol ho j (x,g w.2) ⟨hx,hy⟩).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).mul analyticAt_const

variable [CompleteSpace Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

theorem assigned [CompleteSpace Z] (ho : IsOpen J') (ha : AnalyticOnNhd ℂ g J) (hg : MapsTo g J J')
    (ht : L.dep t) (hr : P.Ready (L.coeff t)) (hb : AnalyticOnNhd ℂ (bg t) J)
    (hd : 0 < δ) (hδ : D.base H.A*δ ≤ 1/4) (hv : P.Normal V t.isLt.le (fun _ => 0)) :
    ∃ W,P.Normal W t.isLt.le (H.jet 0 0 ∘ g) ∧
      ∀ w,w.2 ∈ J → ‖V w‖ < 1 → W w = D.column H g t δ w (V w) := by
  let S := sphere (0:ℂ) 1
  let φ := fun w : Y × ℂ => (w.2,g w.1)
  have he : AnalyticOnNhd ℂ φ (J ×ˢ S) := fun w hw => analyticAt_snd.prod ((ha _ hw.1).comp analyticAt_fst)
  have hm : MapsTo φ (J ×ˢ S) (ball 0 8 ×ˢ J') := fun w hw =>
    ⟨closedBall_subset_ball (by norm_num : (1:ℝ)<8) (sphere_subset_closedBall hw.2),hg hw.1⟩
  let E := D.over S
  let F := smooth t δ (E.scaled H.column φ)
  have hf : (P.over S).Normal F t.isLt.le (H.column 0 ∘ φ) :=
    E.supported (P.over S) (H.data ho) he hm ht hr (fun w hw => (hb _ hw.1).comp analyticAt_fst) hd hδ (isOpen_ball.prod ho)
  have hc := Normal.sample (b:=0) zero_lt_one hv hf (fun _ _ => mem_ball_self zero_lt_one)
  have hu : AnalyticOnNhd ℂ (H.jet 0 0 ∘ g) J := fun y hy => (H.analytic _ _ _ (hg hy)).comp (ha _ hy)
  refine ⟨_,hc.adjust hu,?_⟩
  intro w hw hx
  have h₀ : sample (b:=0) zero_lt_one (fun z => H.column 0 (z,g w.2)) 0 = H.jet 0 0 (g w.2) := by
    rw [sample_eq _ _ (mem_ball_self zero_lt_one),H.column_zero]
    intro z hz
    have hz := closedBall_subset_ball (by norm_num : (1:ℝ)<8) hz
    exact (H.column_hol ho _ (z,g w.2) ⟨hz,hg hw⟩).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have h₁ : (fun z => F (w.1,w.2,z)) = D.column H g t δ w := by
    funext z; unfold F; rw [E.smooth_eq]; rfl
  change sample (b:=0) zero_lt_one (fun z => F (w.1,w.2,z)) (V w) +
    (H.jet 0 0 (g w.2) - sample (b:=0) zero_lt_one (fun z => H.column 0 (z,g w.2)) 0) = _
  rw [h₀,sub_self,add_zero,h₁]
  exact sample_eq _ (D.column_analytic H ho (hg hw)) (mem_ball_zero_iff.mpr hx)

end Carrier
end Canvas
end Hilbert16.Flags.Layout
