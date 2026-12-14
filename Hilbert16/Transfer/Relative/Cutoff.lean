module

public import Hilbert16.Transfer.Relative.Window

@[expose] public section

/-! Realization below a turning scale by Gevrey truncation
at its modulus, with joint regularity for compact averages. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t : Fin (n+1)}


open Moving
variable {q : Fin (n+1)} {a b : ℕ}

open Relative
variable {S : ℂ × Y → ℂ} {G : ℕ → Y → ℂ}

open Gevrey
variable {δ B' d : ℝ}

variable {H : ℕ → Point n Y → ℂ} {C K' : ℝ}


def cutoff (t : Fin (n+1)) (δ : ℝ) (H : ℕ → Point n Y → ℂ) (x : Point n Y) :=
  Gevrey.truncate (δ*‖x.1 t‖) (fun j => H j x)

omit [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma cutoff_eq : T.eval ord (cutoff t δ H) = T.realize t δ (fun j => T.eval ord (H j)) := by
  funext x
  unfold cutoff eval Moving.realize
  rw [T.modulus_eq]
  rfl

def Coefficients (t i : Fin (n+1)) (H : ℕ → Point n Y → ℂ) (C K' : ℝ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → P.SafeBook A →
    ∀ᶠ x in T.points 0 (T.annulus i), ∀ j, AnalyticAt ℂ (T.loose (H j) x.1) (x.2,ord x) ∧
      ‖T.eval ord (H j) x‖ ≤ Gevrey.major C (K'/T.modulus t x) j

variable {P} (ht : P.Saturated t) (hi : L.child t ≤ i) (hu : i < t)
  (hp : P.Coefficients t i H C K') (hd : 0 < δ) (hc : 0 ≤ C) (hk : 0 ≤ K') (hs : K'*δ ≤ 1/4)
include ht hi hu hd hk hs

lemma Saturated.order : ∀ᶠ x in T.points 0 (T.annulus i), Order K' δ (T.modulus t x) := by
  have hw := (T.modulus_large ht.dep hi hu 0).mono_left (T.annulus_zone _ _)
  exact ((hw.const_mul_atTop hd).eventually_ge_atTop 8).mono fun _ hx => ⟨hd,hk,hs,hx⟩

include hp hc

lemma Saturated.fixed_cutoff (h : T.Inputs bg J K ord) (hA : P.SafeBook A) (N : ℕ) :
    ∀ᶠ x in T.points 0 (T.annulus i),
      ‖T.eval ord (cutoff t δ H) x - (∑ k ∈ Finset.range N,T.eval ord (H k)) x‖ ≤
        2*Gevrey.major C K' N / (T.modulus t x)^N := by
  have hw := ((T.modulus_large ht.dep hi hu 0).mono_left (T.annulus_zone _ _)).const_mul_atTop hd
  filter_upwards [ht.order (T := T) hi hu hd hk hs,hp T h hA,hw.eventually_ge_atTop N] with x hv hh hN
  rw [cutoff_eq,Finset.sum_apply]
  exact hv.fixed hc hN (fun j _ => (hh j).2)

lemma Saturated.valid_cutoff [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] :
    P.Valid i (cutoff t δ H) := by
  intro β m _ A B U p T ord K h hA
  obtain ⟨Y',hY⟩ := h.control
  have he := hp T h hA
  have ho := (h.band.higher (Fin.zero_le i)).hol.filter_mono (T.annulus_zone _ _)
  have hb : T.PoleSmall i (fun x => ‖T.eval ord (cutoff t δ H) x‖) := by
    refine (PoleSmall.const (2*Gevrey.major C K' 0)).mono ?_
    filter_upwards [ht.fixed_cutoff hi hu hp hd hc hk hs h hA 0] with x hx
    simp only [Finset.range_zero,Finset.sum_empty,Pi.zero_apply,sub_zero,pow_zero,div_one] at hx
    rw [abs_norm]
    exact hx.trans (le_abs_self _)
  refine ⟨?_,?_,hb⟩
  · rw [cutoff_eq]
    refine (T.gevrey_regular_on ht.dep hi hu hY hd hc hk hs (T.annulus_zone i 0) ?_).row_of
    filter_upwards [he,ho] with x hx ho j _
    exact ⟨(hx j).1.comp_of_eq (analyticAt_id.prod ho) rfl,(hx j).2⟩
  filter_upwards [he,(T.dependent_log (k := 0) ht.dep hi hY).filter_mono (T.annulus_zone _ _)] with x hx hv
  let w := fun u : ℂ × Y => δ*‖T.Z t (x.1,u.1)‖
  have hw : ContDiffAt ℝ 1 w (x.2,ord x) := by
    unfold w
    simp only [← T.modulus_eq]
    have hf : AnalyticAt ℂ (fun u : ℂ × Y => T.logScale t (x.1,u.1)) (x.2,ord x) :=
      hv.1.comp_of_eq analyticAt_fst rfl
    exact contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp _ hf.restrictScalars.contDiffAt).exp
  obtain ⟨N,hN⟩ := exists_nat_gt (w (x.2,ord x))
  exact Gevrey.smooth (A := fun j => T.loose (H j) x.1) hw hN (fun j _ => (hx j).1.restrictScalars.contDiffAt)

end SmallSlope
end Hilbert16.Flags.Layout
