module

public import Hilbert16.Flags.ModelInput
public import Hilbert16.Flags.FamilyPull

@[expose] public section

/-! Uniform holomorphic endpoints and jointly smooth Gevrey rows. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {A B U p : ℝ} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {i : Fin (n+1)}
  {T : L.Moving m A B U p} [m.NeBot] {ord : β × ℂ → Y}

namespace Model
variable (P : L.Model bg J)

lemma outer_value (h : T.Inputs bg J K ord) (hs : P.Safe A) :
    ∀ᶠ x in T.points 0 (T.zone P.r), AnalyticAt ℂ P.endpt (P.action (T.point ord x),ord x) := by
  obtain ⟨_,hC⟩ := P.ordinary h
  have hb := hC.restrict (T.zone_le (Fin.zero_le P.r) 0)
  have ho := h.band.higher (Fin.zero_le P.r)
  have hq := T.action_domain P.c hs.1 hs.2.2.1 hb.bound
  obtain ⟨⟨_,hd⟩,_⟩ := P.endpoint ord _ hq ⟨K,h.subset,ho.compact,ho.mem⟩
  exact hd.mono fun _ h => h.1

lemma outer (hs : P.Safe A) : L.OuterAll A bg J P.value := by
  intro β m _ B U p T ord K h
  have ho := h.band.higher (Fin.zero_le (Fin.last n))
  filter_upwards [ho.mem,(P.outer_value h hs).filter_mono (T.zone_le (Fin.le_last _) 0)] with x hx ha
  have hp (j : Fin (n+1)) : AnalyticAt ℂ (fun u : Point n Y => u.1 j) (T.point ord x) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt _).comp analyticAt_fst
  have hf : AnalyticAt ℂ P.action (T.point ord x) :=
    (analyticAt_const.mul (hp P.r)).add ((Finset.analyticAt_fun_sum _ (fun j _ => analyticAt_const.mul (hp j))).add
      ((P.affine _ (h.subset hx)).comp_of_eq analyticAt_snd rfl))
  exact ha.comp_of_eq (hf.prod analyticAt_snd) rfl

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

lemma joint_value (h : T.Inputs bg J K ord) (hs : P.Safe A) (hi : P.r ≤ i) : T.Joint ord i P.value := by
  have ho := h.band.higher (Fin.zero_le i)
  have hl := (T.layer_hol P.c (Finset.Iio P.r) (fun _ h _ => (Finset.mem_Iio.mp h).le.trans hi) 0).filter_mono
    (T.sectors 0 _)
  filter_upwards [ho.mem,(P.outer_value h hs).filter_mono (T.zone_le hi 0),hl,
    (T.Z_hol hi 0).filter_mono (T.sectors 0 _)] with x hx ha hl hz
  have hh : AnalyticAt ℂ (T.loose P.action x.1) (x.2,ord x) :=
    (analyticAt_const.mul (hz.comp_of_eq analyticAt_fst rfl)).add
      ((hl.comp_of_eq analyticAt_fst rfl).add ((P.affine _ (h.subset hx)).comp_of_eq analyticAt_snd rfl))
  have hv : AnalyticAt ℂ (T.loose P.value x.1) (x.2,ord x) := ha.comp_of_eq (hh.prod analyticAt_snd) rfl
  exact hv.restrictScalars.contDiffAt

omit [m.NeBot] in
lemma smooth_row {z : ℂ × Y} {x : β} (v : ℕ) (hy : z.2 ∈ J)
    (hw : ContDiffAt ℝ 1 (fun w : ℂ × Y => ‖T.Z P.r (x,w.1)‖) z)
    (hc : AnalyticAt ℂ (T.loose (P.charge (Finset.Iic i)) x) z)
    (ha : AnalyticAt ℂ (T.loose P.action x) z) (hn : T.loose P.action x z ≠ 0) :
    ContDiffAt ℝ 1 (T.loose (P.row i v) x) z := by
  let Q := T.loose P.action x
  let V := fun w : ℂ × Y => (P.E v).δ * ‖T.Z P.r (x,w.1)‖
  let G := fun u j (w : ℂ × Y) => P.g v u j w.2 / (Q w)^j
  have he : T.loose (P.row i v) x = fun w =>
      Complex.exp ((-((v:ℝ)*P.γ):ℝ) * T.loose (P.charge (Finset.Iic i)) x w) *
      ∑ u ∈ Finset.range (v+1), (Q w)^u * Gevrey.realize V (G u) w := by
    funext w
    simp only [Moving.loose,row,One.child,One.row,Pi.mul_apply,Pi.pow_apply,Finset.sum_apply]
    rfl
  rw [he]
  have hh : AnalyticAt ℂ (fun w => Complex.exp ((-((v:ℝ)*P.γ):ℝ) *
      T.loose (P.charge (Finset.Iic i)) x w)) z := (analyticAt_const.mul hc).cexp
  refine hh.restrictScalars.contDiffAt.mul (ContDiffAt.sum fun u hu => ?_)
  obtain ⟨d,hd⟩ := exists_nat_gt (V z)
  refine (ha.pow u).restrictScalars.contDiffAt.mul (Gevrey.smooth (N := 1) (contDiffAt_const.mul hw) hd ?_)
  intro j _
  have hf : AnalyticAt ℂ (G u j) z := ((P.analytic _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)) _
    _ hy).comp_of_eq analyticAt_snd rfl).div (ha.pow j) (pow_ne_zero _ hn)
  exact hf.restrictScalars.contDiffAt

lemma joint_row [l.NeBot] (h : T.Inputs bg J K ord) (hs : P.Safe A)
    (hi : L.child P.r ≤ i) (hr : i < P.r) (v : ℕ) : T.Joint ord i (P.row i v) := by
  obtain ⟨_,_,_,he,_⟩ := P.passage h hs
  have H := he.intermediate hi hr
  have hd := H.shape P.rate (he.ordinary hi).bound
  have ha := H.analytic (k := 0) (G := 0) (Eventually.of_forall fun _ => analyticAt_const) P.ρ
  have hl := (T.layer_hol P.c (Finset.Iic i) (fun _ h _ => Finset.mem_Iic.mp h) 0).filter_mono (T.sectors 0 _)
  filter_upwards [(h.band.higher (Fin.zero_le i)).mem,hl,hd,ha,
    T.dependent_log (k := 0) P.dep hi H.holo] with x hx hl hd ha hw
  have hg := P.affine _ (h.subset hx)
  have hh : AnalyticAt ℂ (T.loose (P.charge (Finset.Iic i)) x.1) (x.2,ord x) :=
    (hl.comp_of_eq analyticAt_fst rfl).add (hg.comp_of_eq analyticAt_snd rfl)
  have hq : AnalyticAt ℂ (T.loose P.action x.1) (x.2,ord x) := by
    have he : T.loose P.action x.1 = fun z : ℂ × Y => T.action P.c P.r P.ρ 0 (x.1,z.1)+P.a z.2 := by
      funext z
      change _+(_+P.a z.2) = (_+(_+0))+P.a z.2
      rw [add_zero,add_assoc]
      rfl
    rw [he]
    exact (ha.comp_of_eq analyticAt_fst rfl).add (hg.comp_of_eq analyticAt_snd rfl)
  have hn : T.loose P.action x.1 (x.2,ord x) ≠ 0 :=
    norm_pos_iff.mp ((mul_pos (half_pos P.rate) (Real.exp_pos _)).trans_le hd.1)
  refine P.smooth_row v (h.subset hx) ?_ hh hq hn
  simp only [← T.modulus_eq]
  have hf : AnalyticAt ℂ (fun u : ℂ × Y => T.logScale P.r (x.1,u.1)) (x.2,ord x) :=
    hw.1.comp_of_eq analyticAt_fst rfl
  exact (Complex.reCLM.contDiff.contDiffAt.comp _ hf.restrictScalars.contDiffAt).exp

end Model
end Hilbert16.Flags.Layout


