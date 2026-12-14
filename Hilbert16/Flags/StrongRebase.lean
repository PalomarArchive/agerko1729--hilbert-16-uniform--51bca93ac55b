module

public import Hilbert16.Flags.StrongCharacter

@[expose] public section

/-! Analytic changes of ordinary inputs may move independently of the background,
provided their values agree at the base point. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {X Y E : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
  {bg : Fin (n+1) → Y → ℂ} {x : X} {y : Y}
  {v : X → Fin (n+1) → ℂ} {k r : X → Y}

def place (v : X → Fin (n+1) → ℂ) (r : X → Y) (w : Point n X) : Point n Y := (w.1 + v w.2,r w.2)

theorem StrongValue.place {F : Point n Y → ℂ} {g : Y → ℂ} (hf : L.StrongValue bg y F g)
    (hk : AnalyticAt ℂ k x) (hr : AnalyticAt ℂ r x) (hv : AnalyticAt ℂ v x)
    (h₁ : k x = y) (h₂ : r x = y) (h₃ : v x = 0) :
    L.StrongValue (fun i => bg i ∘ k) x (F ∘ place v r) (g ∘ r) := by
  let u := fun t : X × Point n X => (k t.1,t.2.1 + v (shiftOrd t),r (shiftOrd t)-k t.1)
  have he : u (x,0) = (y,0) := by simp [u,shiftOrd,h₁,h₂,h₃]
  have ha : AnalyticAt ℂ u (x,0) := by
    have hs := analytic_shiftOrd (x,(0 : Point n X))
    have hb : AnalyticAt ℂ (fun t : X × Point n X => k t.1) (x,0) := hk.comp_of_eq analyticAt_fst rfl
    exact hb.prod (((analyticAt_fst.comp analyticAt_snd).add (hv.comp_of_eq hs (add_zero _))).prod
      ((hr.comp_of_eq hs (add_zero _)).sub hb))
  unfold StrongValue at hf
  rw [← he] at hf
  refine (hf.pull ha).congr (Eventually.of_forall ?_) (Eventually.of_forall ?_)
  · intro w
    change F (w.1 + (w.2.2.1 + v (shiftOrd w.2)), k w.2.1 + (r (shiftOrd w.2)-k w.2.1)) =
      F ((w.1+w.2.2.1) + v (shiftOrd w.2),r (shiftOrd w.2))
    rw [add_assoc,add_sub_cancel]
  intro t
  change g (k t.1 + (r (shiftOrd t)-k t.1)) = g (r (shiftOrd t))
  rw [add_sub_cancel]

theorem StrongValue.rebase {F : Point n Y → ℂ} {g : Y → ℂ} (hf : L.StrongValue bg y F g)
    (hk : AnalyticAt ℂ k x) (hr : AnalyticAt ℂ r x) (h₁ : k x = y) (h₂ : r x = y) :
    L.StrongValue (fun i => bg i ∘ k) x (F ∘ Prod.map id r) (g ∘ r) := by
  have hu := hf.place (v := fun _ => 0) hk hr analyticAt_const h₁ h₂ rfl
  have he : Layout.place (n := n) (fun _ => 0) r = Prod.map id r := by funext w; simp [Layout.place,Prod.map]
  rwa [he] at hu

theorem StrongMap.rebase [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Point n Y → E} {g : Y → E}
    (hf : L.StrongMap bg y F g)
    (hk : AnalyticAt ℂ k x) (hr : AnalyticAt ℂ r x) (h₁ : k x = y) (h₂ : r x = y) :
    L.StrongMap (fun i => bg i ∘ k) x (F ∘ Prod.map id r) (g ∘ r) :=
  fun p => StrongValue.rebase (F := p ∘ F) (g := p ∘ g) (hf p) hk hr h₁ h₂

end Hilbert16.Flags.Layout



