module

public import Hilbert16.Transfer.Relative.Join

@[expose] public section

/-! On the turning collar, an exponential in the modulus beats
all prescribed orders in the real part. -/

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


variable {P} {W Z D : Point n Y → ℂ}

lemma TaylorStep.flat (hh : P.TaylorStep i Z D H) (he : P.Flat i W Z) : P.TaylorStep i W D H := by
  intro β m _ A B U p T ord K h hs edge hε a ha hz d N hN
  simpa only [sub_add_sub_cancel] using (he T h hs hε d).add (hh T h hs hε a ha hz d N hN)

omit [m.NeBot] in
lemma collar_estimate {edge : Filter (β × ℂ)} (he : T.Border i edge) (hd : 0 < δ) {W : β × ℂ → ℂ}
    (hw : ∀ᶠ x in edge, ‖W x‖ ≤ C*Real.exp (-δ*T.modulus i x)) (d : ℝ) :
    Expansion.Estimate edge (T.re i) W d := by
  refine ⟨C,?_⟩
  have hpos := lt_of_lt_of_le one_pos (le_max_right d 1)
  filter_upwards [hw,he.narrow (div_pos hd hpos),
    ((T.re_large i 0).eventually_ge_atTop 0).filter_mono he.zone] with x hx hg hy
  refine hx.trans ((mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp C] : C ≤ Real.exp C)
    (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  rw [div_mul_eq_mul_div,le_div_iff₀ hpos] at hg
  linarith only [hg,mul_le_mul_of_nonneg_right (le_max_left d 1) hy]

variable (ht : P.Saturated t) (hB : P.Window t B') (X : Profile P.R J S G) (hδ : Room X.K B' δ t.val)
include ht hB X hδ

theorem Saturated.flat_profile (hq : q ≤ t) : P.Flat t (P.pull t q S) (P.smoothAt t q δ G) := by
  intro β m _ A B U p T ord K h hs ε he d
  have hv := he.annulus
  have h₀ := (L.child_lt ht.dep).le
  have ho := ht.order_le (T := T) h₀ le_rfl hδ.pos (mul_nonneg X.base hB.1.le) hδ.one
  refine collar_estimate he (by linarith [hδ.pos] : 0 < δ/8) (C := 5*X.C) ?_ d
  filter_upwards [ho.filter_mono hv,(ht.window hB h hs.1 ht.lt hq).filter_mono hv, ht.contact h hs.1 hq he,
    (ht.pieceMargin h hs.1 le_rfl ht.lt hq).filter_mono hv,
    (h.band.higher (Fin.zero_le t)).mem.filter_mono he.zone] with x ho hx hc hm hy
  rw [Pi.sub_apply,P.smooth_eq]
  exact X.toColumn.compare hx (h.subset hy) ho (X.error hm hc (X.at_center hm) (h.subset hy))

end SmallSlope
end Hilbert16.Flags.Layout
