module

public import Hilbert16.Interior.SectorCutoff
public import Hilbert16.Interior.SectorDefect

@[expose] public section

/-! # Smoothness of the shifted charge cutoff on lower annuli -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
variable {r i : Fin (n+1)} (P : L.Canvas bg J)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Moving
variable {t : Fin (n+1)} {δ : ℝ} {H : ℕ → Point n Y → ℂ} {C K' : ℝ}
open Gevrey
open Sector Gluing
variable {a : ℝ}

def guard (r : Fin (n+1)) (δ a : ℝ) (F : ℕ → Point n Y → ℂ) (w : Point n Y) :=
  Gevrey.truncate (δ*‖w.1 r‖-a) (fun n => F n w)

def Charged (r i : Fin (n+1)) (δ : ℝ) (F : ℕ → Point n Y → ℂ) (C : ℝ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → P.SafeBook A →
    ∀ᶠ x in T.points 0 (T.annulus i), ∀ j : ℕ,(j:ℝ) ≤ δ*T.modulus r x →
      AnalyticAt ℂ (T.loose (F j) x.1) (x.2,ord x) ∧ ‖T.eval ord (F j) x‖ ≤ C*decay j

variable {P} (hr : L.dep r) (hj : L.child r ≤ i) (hi : i < r) (hd : 0 < δ) (ha : 0 ≤ a) (hC : 0 ≤ C)
    {F : ℕ → Point n Y → ℂ} (hF : P.Charged r i δ F C)
include hr hj hi hd ha hC hF

theorem guard_valid [CompleteSpace Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] : P.Valid i (guard r δ a F) := by
  intro β m _ A B U p T ord K h₀ hA
  let g := fun j => T.eval ord (F j)
  let W := T.modulus r
  let f := T.eval ord (guard r δ a F)
  obtain ⟨M,hb⟩ := h₀.control
  have ho := T.annulus_zone i 0
  have hw := (T.modulus_large hr hj hi 0).mono_left ho
  have ht := (hw.const_mul_atTop hd).eventually_ge_atTop (4*(a+2))
  have hl := (T.dependent_log (k := 0) hr hj hb).filter_mono ho
  have hg := hF T h₀ hA
  have he : f = fun x => truncate (δ*W x-a) (fun j => g j x) := by
    funext x; unfold W; rw [T.modulus_eq]; rfl
  have hf : ∀ᶠ x in T.points 0 (T.annulus i),‖f x‖ ≤ 2*C := by
    filter_upwards [hg] with x hx
    rw [he]
    exact geom_cut (fun j hv => (hx j (hv.le.trans (sub_le_self _ ha))).2) hC
  have hp : T.PoleSmall i (fun x => ‖f x‖) := (PoleSmall.const (2*C)).mono
    (hf.mono fun x hx => by rw [abs_norm]; exact hx.trans (le_abs_self _))
  have hu : T.JointRow ord i (guard r δ a F) := by
    filter_upwards [hg,hl] with x hx hv
    let w := fun u : ℂ × Y => δ*‖T.Z r (x.1,u.1)‖-a
    have hW : ContDiffAt ℝ 1 w (x.2,ord x) := by
      unfold w
      simp only [← T.modulus_eq]
      have hf : AnalyticAt ℂ (fun u : ℂ × Y => T.logScale r (x.1,u.1)) (x.2,ord x) :=
        hv.1.comp_of_eq analyticAt_fst rfl
      exact (contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp _ hf.restrictScalars.contDiffAt).exp).sub contDiffAt_const
    have hn : w (x.2,ord x) < (upper δ (W x):ℝ) := by
      unfold w W; rw [← T.modulus_eq]
      simpa [upper] using (sub_le_self (δ*T.modulus r x) ha).trans_lt (Nat.lt_floor_add_one _)
    have hd' : 0 ≤ δ*T.modulus r x := mul_nonneg hd.le (Real.exp_pos _).le
    refine Gevrey.smooth (A:=fun j => T.loose (F j) x.1) hW hn fun j hj => ?_
    exact (hx j ((Nat.cast_le.mpr (Nat.le_of_lt_succ hj)).trans (Nat.floor_le hd'))).1.restrictScalars.contDiffAt
  refine ⟨?_,hu,hp⟩
  have hh := (h₀.band.higher (Fin.zero_le i)).hol.filter_mono ho
  have h : ∀ᶠ x in T.points 0 (T.annulus i), ∀ j : ℕ,(j:ℝ) ≤ δ*T.modulus r x →
      AnalyticAt ℂ (sectionAt x.1 (g j)) x.2 ∧ ‖g j x‖ ≤ C*decay j := by
    filter_upwards [hg,hh] with x hx hv j hj
    exact ⟨(hx j hj).1.comp_of_eq (analyticAt_id.prod hv) rfl,(hx j hj).2⟩
  change T.RowRegular i f
  refine Regular.row_of ⟨?_,.bounded hf,?_⟩
  · filter_upwards [hu,hh] with x hx hv
    exact ContDiffAt.comp (f:=fun z : ℂ => (z,ord (x.1,z))) x.2 hx (contDiffAt_id.prodMk (hv.restrictScalars.contDiffAt))
  rw [he]
  obtain ⟨H,hH,h'⟩ := geom_shift
  have hx : 0 < δ/32 := by positivity
  have hp := hw.eventually (Defects.poly_exp (H*C*δ) 1 hx)
  have hm := T.cost i 0 (T.annulus i) ⟨one_pos,le_rfl⟩ hx (show (0:ℝ) ≤ 2 by norm_num)
  refine ⟨1,⟨one_pos,le_rfl⟩,δ/16,by positivity,?_⟩
  filter_upwards [hl,h,ht,hp,hm,(T.modulus_cost hr hj hi 0).filter_mono ho] with x hl hg ht hp hm hW
  have ht' := h' (A := fun j => sectionAt x.1 (g j)) hl.1 hd ha ht hC hg
  obtain ⟨_,hZ,_,hm⟩ := hm _ hW
  refine .inr ⟨W x,hW,ht'.trans ?_⟩
  have hd' : ‖deriv (sectionAt x.1 (T.logScale r)) x.2‖ ≤ Real.exp (δ/32*W x) :=
    hl.2.trans (Real.exp_le_exp.mpr (by unfold W; linarith))
  rw [pow_one] at hp
  change H*C*(δ*W x)*_ * Real.exp (-(δ/8)*W x) ≤ _
  rw [← mul_assoc (H*C)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hp hd' (norm_nonneg _) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  unfold W
  ring


end Canvas
end Hilbert16.Flags.Layout
