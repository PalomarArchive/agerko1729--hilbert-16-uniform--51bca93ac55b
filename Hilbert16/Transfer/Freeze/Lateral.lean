module

public import Hilbert16.Transfer.Freeze.Hol
public import Hilbert16.Flags.Freezing.Splice

@[expose] public section

/-! Cauchy estimates for a branch that is fixed only locally around
each evaluation point. At nonterminal active scales the branch cut
does not meet the evaluation point. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer AnalyticSeries
variable {α β Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {i t : Fin (n+1)} {A B U p e M C : ℝ} {m : Filter β} [m.NeBot]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {G : Bool → Point n Y → ℂ}
  [NormedAddCommGroup Y] (T : L.Moving m A B U p) (ord : β × ℂ → Y)

lemma Moving.lower_tag (hu : i < Fin.last n) (he : e ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ x in T.points 0 (T.active i e),
      Tree.sign =ᶠ[𝓝 (lowerPoint i (T.point ord x))] fun _ => Tree.sign (T.point ord x) := by
  filter_upwards [T.active_sign hu he 0] with x hx
  have hn : ((lowerPoint i (T.point ord x)).1 0).im ≠ 0 := by simpa [lowerPoint,Moving.point] using hx
  simpa only [lower_sign] using Tree.sign_local hn

variable [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

theorem FreezingOn.lateral (hi : i < Fin.last n) (hr : ∀ z σ,G σ z = G σ (lowerPoint i z))
    (hh : ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y},M ≤ A → T.Inputs bg J K ord → ∀ e : ℝ,
      ∀ᶠ v in T.halo ord i e,let σ := Tree.sign (T.point ord v.1)
        AnalyticAt ℂ (G σ) v.2 ∧ ‖G σ v.2‖ ≤ C) :
    L.FreezingOn M bg J i (fun w => G (Tree.sign w) w) := by
  let F := fun w => G (Tree.sign w) w
  refine ⟨.holo F,fun _ _ => rfl,?_⟩
  intro A hA β m _ B U p T ord K h
  filter_upwards [TestPath.small_parameters one_pos] with e he N
  apply T.Frozen_price
  refine ⟨1,one_pos,|(N:ℝ)+1|+N*(N+1+1)+|C|,?_⟩
  filter_upwards [T.lower_tag ord hi he,(T.halo_iff _ _ _).mp (hh T hA h e),
    ((T.re_large i 0).eventually_ge_atTop 0).filter_mono (T.active_zone i e 0)] with x ht hx hp
  let z := T.point ord x
  let σ := Tree.sign z
  let y := lowerPoint i z
  have hu : 1 ≤ 1+T.re i x := by linarith
  have heq : F =ᶠ[𝓝 y] G σ := ht.mono fun w hw => congrArg (fun s => G s w) hw
  have hb : Bound (G σ) y (Real.exp (-T.re i x)) (Real.exp (|C| *(1+T.re i x))) :=
    ⟨fun w hw => (hx w hw).1,fun w hw => (hx w hw).2.trans (Gevrey.constant_exp C hu)⟩
  have ha := (hb.hol y (mem_closedBall_self (Real.exp_pos _).le)).congr heq.symm
  refine ⟨?_,ha.restrictScalars.contDiffAt,ha,rfl,?_,?_⟩
  · refine .of_forall fun w v _ hv => ?_
    change G _ v = G (Tree.sign w) w
    rw [← hv,lower_sign]; exact hr _ _
  · exact (Gevrey.jetSum_congr heq N).le.trans (hb.exp_sum zero_le_one hu (Real.exp_le_exp.mpr (by linarith)) N)
  change L.JetDamped _ _ _ (jetSize N (F-F) _)
  rw [sub_self]
  simpa [jetSize] using JetDamped.zero (L := L) (i := i) (z := T.point ord x) (r := 1)

end Hilbert16.Flags.Layout
