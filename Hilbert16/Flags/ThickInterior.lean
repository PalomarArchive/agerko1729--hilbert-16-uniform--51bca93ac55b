module

public import Hilbert16.Flags.VicinityTest
public import Hilbert16.Insertion.Thick

@[expose] public section

/-! Every real test with vanishing free drift and linked ordinary
values reaches the staged holomorphic cores. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.System
open Flags Layout Elimination
variable {α β Y : Type} {D : System α} {q : β → Space D.f}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [LocallyCompactSpace Y]
  {ord : β → Y} {bg : Fin (D.n+1) → Y → ℂ} {y : Y}

theorem Vicinity.interior {m : Ultrafilter β} (U : D.Vicinity q (m : Filter β)) (hD : D.Total)
    (hy : Tendsto ord (m : Filter β) (𝓝 y)) (hl : ∀ᶠ w in (m : Filter β), D.linked id bg (q w,ord w)) :
    Tendsto (fun w => D.sensed id (q w,ord w)) (m : Filter β) (D.M.interiorFilter bg y) := by
  rintro s ⟨J,hJ,d,hA⟩
  obtain ⟨K,hk,hc,hs⟩ := compact_refine hJ
  obtain ⟨A,hA,B,T,hd,hb,hM,he⟩ := (hA.and (U.tests hD d)).exists
  let o := fun w : β × ℂ => ord w.1
  have hi : T.Inputs bg J K o := by
    refine ⟨hs,⟨hc,(hy.comp (T.anchor _ _)).eventually hk,.of_forall fun w =>
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => ord w.1) w.2)⟩,?_,hM⟩
    filter_upwards [(T.anchor _ _).eventually hl,(T.anchor _ _).eventually hb] with w hw hb i hi
    rw [hb]
    exact hw i hi
  change ∀ᶠ w in (m : Filter β),D.sensed id (q w,ord w) ∈ s
  filter_upwards [he,T.every.mp (hA T hi)] with w he ha
  have hb := (T.back d w).le.trans (hd w)
  have hp : T.point o (w,0) = D.sensed id (q w,ord w) := by
    refine Prod.ext (funext fun i => ?_) rfl
    change _ = (D.node i.rev.rev (q w):ℂ)
    rw [Fin.rev_rev]
    exact ((T.D w).scale_ray _ hb).trans (congrArg Complex.ofReal (he i))
  rw [← hp]
  exact ha 0 (((T.D w).core_iff ⟨one_pos,le_rfl⟩).mpr ⟨(T.D w).ray_sector _ hb,(T.D w).ray_margin _ hb⟩) (hd w)

theorem thick_interior {l : Filter β} {b : D.box.Y} (hD : D.Total)
    (hq : Tendsto q l (D.box.drift ×ˢ 𝓝 b)) (hy : Tendsto ord l (𝓝 y))
    (hl : ∀ᶠ w in l, D.linked id bg (q w,ord w)) :
    Tendsto (fun w => D.sensed id (q w,ord w)) l (D.M.interiorFilter bg y) := by
  let S := {w | D.linked id bg w}
  have ht : Tendsto (fun w => (q w,ord w)) l (((D.box.drift ×ˢ 𝓝 b) ×ˢ 𝓝 y) ⊓ 𝓟 S) :=
    tendsto_inf.mpr ⟨hq.prodMk hy,tendsto_principal.mpr hl⟩
  refine Tendsto.comp (g := D.sensed id) ?_ ht
  let u := Prod.map D.box.translate (@id D.box.Y)
  let k := ((atTop : Filter ℕ) ×ˢ 𝓝 (0:D.box.X)) ×ˢ 𝓝 b
  let U : D.Vicinity u k := ⟨_,tendsto_fst.comp tendsto_fst,b,tendsto_snd,by
    simpa only [u,Prod.map_fst,Box.translate,comp_apply,add_sub_cancel_left] using
      (show Tendsto (fun p : (ℕ × D.box.X) × D.box.Y => p.1.2) k (𝓝 0) from tendsto_snd.comp tendsto_fst)⟩
  rw [D.box.thick_at,prod_map_left,← map_inf_principal_preimage,tendsto_map'_iff,Tendsto,map_le_iff_le_comap,le_iff_ultrafilter]
  intro m hm
  rw [← map_le_iff_le_comap]
  exact (U.comp (tendsto_fst.mono_left (hm.trans inf_le_left))).interior hD
    (tendsto_snd.mono_left (hm.trans inf_le_left)) (le_principal_iff.mp (hm.trans inf_le_right))

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [LocallyCompactSpace Y] in
theorem add_drift {l : Filter β} {x v : β → D.box.X} (hx : Tendsto x l D.box.free) (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun w => x w + v w) l D.box.drift := by
  refine Tendsto.comp (g := fun w : D.box.X × D.box.X => w.1 + w.2) ?_ (hx.prodMk hv)
  rw [show D.box.free = map D.box.x atTop from rfl,prod_map_left,tendsto_map'_iff]
  exact tendsto_map

end Hilbert16.Insertion.System

