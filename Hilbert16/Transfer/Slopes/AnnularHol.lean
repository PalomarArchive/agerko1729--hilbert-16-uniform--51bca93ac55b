module

public import Hilbert16.Transfer.Slopes.Slit
public import Hilbert16.Transfer.Slopes.Holo

@[expose] public section

/-! Angular analyticity of a partially released unit. Each
quotient is a single exponential in the lower scales. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t v j : Fin (n+1)}


namespace Moving
variable (T)

def AnnularHol (ord : β × ℂ → Y) (i : Fin (n+1)) (W : Point n Y → ℂ) :=
  ∀ᶠ x in T.points 0 (T.annulus i), AnalyticAt ℂ (T.loose W x.1) (x.2,ord x)

variable {T} (h : T.Inputs bg J K ord) {W : Point n Y → ℂ}

omit [m.NeBot] in
lemma AnnularHol.joint [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (ha : T.AnnularHol ord i W) : T.JointRow ord i W :=
  ha.mono fun _ hx => hx.restrictScalars.contDiffAt

lemma AnnularHol.regular (ha : T.AnnularHol ord i W) (ho : T.OnBand ord K 0)
    (hi : i < Fin.last n) (hg : T.PoleGrowth i 0 (T.annulus i) (T.eval ord W)) :
    T.RowRegular i (T.eval ord W) := by
  refine (PoleRegular.of_hol ?_ hg).row hi.ne
  filter_upwards [ha,(ho.higher (Fin.zero_le i)).hol.filter_mono (T.annulus_zone _ _)] with x ha ho
  exact ha.comp_of_eq (analyticAt_id.prod ho) rfl

omit [m.NeBot] in
lemma path_hol (hj : j ≤ i) : T.AnnularHol ord i (fun x => x.1 j) := by
  filter_upwards [(T.Z_hol hj 0).filter_mono ((T.annulus_zone i 0).trans (T.sectors 0 i))] with x hx
  exact hx.comp_of_eq analyticAt_fst rfl

include h

lemma Inputs.ord_hol {G : Y → ℂ} (hg : AnalyticOnNhd ℂ G J) : T.AnnularHol ord i (fun x => G x.2) := by
  filter_upwards [(h.band.higher (Fin.zero_le i)).mem.filter_mono (T.annulus_zone _ _)] with x hx
  exact (hg _ (h.subset hx)).comp_of_eq analyticAt_snd rfl

omit [m.NeBot] in
lemma Inputs.bg_hol (hv : L.dep v) : ∀ᶠ x in T.points 0 (T.annulus i), AnalyticAt ℂ (T.b x.1 v) x.2 := by
  obtain ⟨M,hM⟩ := h.control
  filter_upwards [T.here _ _,(T.anchor 0 _).eventually hM] with x hx hb
  exact hb.analytic _ ((T.D x.1).sector_window ((T.D x.1).zone_sector _ hx.1.1)) _ hv

omit [m.NeBot] in
lemma Inputs.scale_hol (hv : L.dep v) (hk : L.child v ≤ i) : T.AnnularHol ord i (fun x => x.1 v) := by
  have hb := T.layer_hol (L.coeff v) (Finset.Iic i) (fun _ h _ => Finset.mem_Iic.mp h) 0
  filter_upwards [hb.filter_mono ((T.annulus_zone i 0).trans (T.sectors 0 i)),h.bg_hol hv] with x hb ha
  change AnalyticAt ℂ (fun w : ℂ × Y => T.Z v (x.1,w.1)) (x.2,ord x)
  simp_rw [T.child_eq hv hk]
  exact (hb.add ha).cexp.comp_of_eq analyticAt_fst rfl

omit [m.NeBot] in
lemma Inputs.quotient_hol (hv : L.dep v) (hj : L.dep j) (hc : Head (L.coeff v - L.coeff j) t) (hk : t ≤ i) :
    T.AnnularHol ord i (fun x => x.1 j/x.1 v) := by
  have hb := T.layer_hol (L.coeff v - L.coeff j) Finset.univ (fun u _ hu =>
    (le_of_not_gt (fun ht => hu (hc.2 u ht))).trans hk) 0
  have he (x) : T.Z j x/T.Z v x =
      Complex.exp (-(T.layer (L.coeff v - L.coeff j) Finset.univ x + (T.b x.1 v x.2-T.b x.1 j x.2))) := by
    change Complex.exp (T.logScale j x) / Complex.exp (T.logScale v x) = _
    rw [← Complex.exp_sub,T.log_rewrite hj,T.log_rewrite hv,T.layer_sub]
    congr 1; ring
  filter_upwards [hb.filter_mono ((T.annulus_zone i 0).trans (T.sectors 0 i)),h.bg_hol hv,h.bg_hol hj] with x hb hv hj
  change AnalyticAt ℂ (fun w : ℂ × Y => T.Z j (x.1,w.1)/T.Z v (x.1,w.1)) (x.2,ord x)
  simp_rw [he]
  exact (hb.add (hv.sub hj)).neg.cexp.comp_of_eq analyticAt_fst rfl

end Moving
end Hilbert16.Flags.Layout
