module

public import Hilbert16.Flags.ResponseAngular

@[expose] public section

/-! At the final transition the two lateral functions can
differ. The sign remains fixed throughout each trial. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}

open Layout Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
    (bg : Fin (n+1) → Y → ℂ) (i : Fin (n+1)) (P : Probe (Point n Y))
    (F : Point n Y → ℂ) (H : RowFormula n Y)

omit [NormedSpace ℝ Y] in
theorem trial_sign (q : Point n Y) (v : Y) (t : ℂ) :
    Tree.sign (L.trialPoint bg v q t) = Tree.sign q := by
  have hd : ¬L.dep 0 := fun h => (Fin.zero_le _).not_gt (L.child_lt h)
  simp [Tree.sign,trialPoint,rebuild,L.regenerated_free bg hd]

variable [IsScalarTower ℝ ℂ Y] {J : Set Y} {D : Tree n Y 0}

theorem ends (q : P.I → Point n Y) (v : Y) (he : P.sample = fun w => L.trialPoint bg v (q w))
    (hc : IsCompact J) (ha : D.Legal J) (ho : ∀ᶠ w in P.l,(P.point w).2 ∈ J) :
    P.Jets (fun j => D.root ∘ P.sample j) := by
  cases D with | pair F =>
    let s := fun w => Tree.sign (q w)
    let u := fun w t => (q w).2 + (t:ℂ) • v
    have hr : (fun j => (Tree.pair F).root ∘ P.sample j) = fun j => F (s j) ∘ u j := by
      funext w t
      simp only [comp_apply,Tree.root,he,trial_sign]
      rfl
    rw [hr]
    have hu : ∀ᶠ w in P.l,u w (P.anchor w) ∈ J := by
      simpa only [Probe.point,he,trialPoint,rebuild,Prod.snd_add,Prod.smul_snd] using ho
    have hh : ∀ᶠ w in P.l,AnalyticAt ℂ (F (s w) ∘ u w) (P.anchor w) :=
      hu.mono fun w hw => (ha _ _ hw).comp_of_eq (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl
    have ht (N : ℕ) : Orders P.l (Complex.re ∘ P.z) 0 N P.anchor u := by
      obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (continuousOn_id : ContinuousOn id J)
      have hv : Rate P.l (Complex.re ∘ P.z) 0 (fun w => u w (P.anchor w)) :=
        Rate.bounded P.large (hu.mono fun w hw => hC _ hw)
      exact Orders.affine (g := fun w => (q w).2) P.large (((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ) hv
    refine ⟨fun _ => hh.mono fun _ hi => hi.restrictScalars.contDiffAt,fun k a ha' => ?_,fun k _ =>
      Rate.zero (hh.mono fun _ hi => CauchyGreen.dbar_eq_zero (axis_hol hi).differentiableAt)⟩
    have hd (j : Bool) : Orders P.l (Complex.re ∘ P.z) 0 k P.anchor (fun w => F j ∘ u w) :=
      (Orders.compact (n := k) P.large hc (fun t h => (ha j t h).restrictScalars) hu).comp (f := u) P.large (ht k)
    filter_upwards [eventually_all.mpr (fun j => (hd j).bound k le_rfl a ha')] with w hw
    exact hw (s w)

end Hilbert16.Flags.Response
