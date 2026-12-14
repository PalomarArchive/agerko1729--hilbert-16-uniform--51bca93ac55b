module

public import Hilbert16.Flags.OperationArray

@[expose] public section

/-! Universal finite transitions and holomorphic outer values for substitution. -/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Generated
variable {α : Type*} {l : Filter α} {f : Frame α} {n q : ℕ} (L : Layout f l n)
  {Y I : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [Fintype I]

def CompactAll (A : ℝ) (bg : Fin (n+1) → Y → ℂ) (J : Set Y) (S : Set (I → ℂ))
    (D : I → Tree n Y q) (h : q ≤ n+1) : Prop :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
    {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → T.CompactFeed ord S D h

variable {L} {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {S : Set (I → ℂ)}
  {A : ℝ} {D : I → Tree n Y q} {h : q ≤ n+1} {F : (I → ℂ) → ℂ}

theorem Certified.operation [DecidableEq I] (hf : ∀ i, L.Certified bg J (D i) h)
    (hd : ∀ i, (D i).Clean) (ht : MapsTo (Tree.tipFeed D) J S)
    (hc : ∀ᶠ A in atTop, L.CompactAll A bg J S D h) (hF : AnalyticOnNhd ℂ F S) :
    L.Certified bg J (Tree.operation D hd F) h := by
  have hl := fun i => (hf i).legal
  refine ⟨Tree.legal_operation D hd F hl ht hF,?_⟩
  filter_upwards [eventually_all.mpr (fun i => (hf i).fits),hc] with A hf hc
  intro β m _ B U p T ord K hK
  exact T.fits_operation hK.subset hK.band hl hd (fun i => hf i T hK) ht (hc T hK) hF

theorem HoloAll.operation [DecidableEq I] {D : I → Tree n Y (n+1)}
    (hf : ∀ i, L.HoloAll A bg J (D i).root) (hd : ∀ i, (D i).Clean)
    (hc : L.CompactAll A bg J S D le_rfl) (hF : AnalyticOnNhd ℂ F S) :
    L.HoloAll A bg J (Tree.operation D hd F).root := by
  intro β m _ B U p T ord K hK
  obtain ⟨V,hv,_,he⟩ := (hc T hK).1
  change ∀ᶠ x in T.points 0 (T.annulus (Fin.last n)), Tree.feed D (T.point ord x) ∈ V at he
  rw [T.annulus_last] at he
  rw [Tree.operation_root]
  filter_upwards [he,eventually_all.mpr (fun i => hf i T hK)] with x hx hf
  exact (hF _ (hv hx)).comp_of_eq (AnalyticAt.pi hf) rfl

theorem holo_generated {P : Type} [Fintype P] (a : Generators (n+1) P I)
    {F : P → Space Y I ℂ → ℂ} (hf : ∀ y ∈ J, ∀ u, AnalyticAt ℂ (F u) (y,0)) :
    ∀ᶠ A in atTop, L.HoloAll A bg J (Tree.generated le_rfl a F).root := by
  have hb := eventually_all.mpr fun j => eventually_buffers (extend le_rfl (a.step j))
  filter_upwards [hb,eventually_gt_atTop (0:ℝ)] with A hb hA
  intro β m _ B U p T ord K hK
  rw [T.generated_eval]
  let χ := character (T.stack le_rfl)
  let R := a.inputs χ
  let i := Fin.last n
  have hr : Tendsto R (T.points 0 (T.zone i)) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun j => T.character_small le_rfl hA (a.pos j) (hb j) 0
  have hl : ∀ᶠ x in T.points 0 (T.zone i), AnalyticAt ℂ (fun w => R (x.1,w)) x.2 := by
    filter_upwards [eventually_all.mpr (fun j => T.character_hol le_rfl (a.step j) 0)] with x hx
    exact AnalyticAt.pi hx
  have ho := hK.band
  have he : ∀ u : P, ∀ᶠ x in T.points 0 (T.zone i),
      AnalyticAt ℂ (fun w => χ (.ofAdd (a.shift u)) (x.1,w) *
        F u (ord (x.1,w),R (x.1,w))) x.2 := by
    intro u
    have hz := T.zone_le (Fin.zero_le i) 0
    obtain ⟨C,hC⟩ := bounded_compact (fun y hy => hf y (hK.subset hy) u)
      ho.compact (ho.mem.filter_mono hz) hr
    filter_upwards [hC,ho.hol.filter_mono hz,hl,T.character_hol le_rfl (a.shift u) 0]
      with x hC ho hl hs
    exact hs.mul (hC.2.comp_of_eq (ho.prod hl) rfl)
  filter_upwards [eventually_all.mpr he] with x hx
  exact Finset.analyticAt_fun_sum _ (fun u _ => hx u)

end Hilbert16.Flags.Layout

