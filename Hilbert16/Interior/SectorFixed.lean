module

public import Hilbert16.Interior.SectorFreezeFixed
public import Hilbert16.Interior.SectorLimit
public import Hilbert16.Interior.SectorScaled

@[expose] public section

/-! # Unbounded carrier with one fixed lateral charge -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving Sector
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : Point n Y → ℂ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

namespace Carrier
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {J' : Set Z} {g : Y → Z}
    {b s δ : ℝ} (D : Carrier J) (H : Row J' b s) (j : ℕ) (ha : AnalyticOnNhd ℂ g J) (hg : MapsTo g J J')
    (hi : t ≤ i) (hu : i < Fin.last n)

def fixed (g : Y → Z) (t : Fin (n+1)) (w : Point n Y) := H.fn (Tree.sign w) j (D.arg t w,g w.2)

include ha hg hi hu in
lemma fixed_hol (h : T.Inputs bg J K ord) : ∀ᶠ x in T.points 0 (T.annulus i),
    ∀ j, AnalyticAt ℂ (T.loose (D.fixed H j g t) x.1) (x.2,ord x) := by
  have hh := T.annulus_zone i 0
  filter_upwards [(D.sector (b:=b) h hi).filter_mono hh,(D.hol h hi).filter_mono hh,
    (h.band.higher (Fin.zero_le i)).mem.filter_mono hh,T.tag_local hu] with x hs hz hy ht j
  have hf := H.hol (T.tag x) j (T.eval ord (D.arg t) x,g (ord x)) ⟨hs,hg (h.subset hy)⟩
  have hp := hz.prod ((ha _ (h.subset hy)).comp_of_eq analyticAt_snd rfl)
  refine (hf.comp_of_eq hp rfl).congr ?_
  filter_upwards [(continuous_fst.tendsto (x.2,ord x)).eventually ht] with w hw
  change H.fn _ _ _ = H.fn _ _ _
  exact congrArg (fun e => H.fn e j (T.loose (D.arg t) x.1 w,g w.2)) hw.symm

include ha hg hi hu in
theorem fixed_local : P.Local i (D.fixed H j g t) := by
  intro β m _ A B U p T ord K h _
  have hh := T.annulus_zone i 0
  refine ⟨H.B*(1/16)^j,?_⟩
  filter_upwards [D.fixed_hol H ha hg hi hu h,(D.sector (b:=b) h hi).filter_mono hh,
    ((D.size h hi).eventually_ge_atTop j).filter_mono hh,(h.band.higher (Fin.zero_le i)).mem.filter_mono hh]
    with x hx hz he hy
  refine ⟨hx j,?_⟩
  have hf := H.bound _ j hz (hg (h.subset hy))
  simp only [growth,max_eq_left (div_le_one_of_le₀ he (norm_nonneg _)),Real.log_one,mul_zero,Real.exp_zero,mul_one] at hf
  exact hf

include ha hg hi in
theorem fixed_limit : P.Converges i (D.fixed H j g t) (H.jet j 0 ∘ g) := by
  intro β m _ A B U p T ord K h _ l hl y hy ho
  have he := hl.trans (T.annulus_zone i 0)
  exact H.fixed_limit j ((D.sector h hi).filter_mono he)
    (((h.band.higher (Fin.zero_le i)).mem.filter_mono he).mono fun _ h' => hg (h.subset h'))
    ((D.size h hi).mono_left he) ((ha _ (h.subset hy)).continuousAt.tendsto.comp ho) (hg (h.subset hy))

include hg in
theorem fixed_flat (hd : 0 < δ) (hδ : D.base H.A*δ ≤ 1/4) :
    P.Flat t (D.fixed H j g t) (smooth t δ (D.scaled (H.jet j) g)) := by
  intro β m _ A B U p T ord K h _ edge he d
  refine border_exp he (div_pos hd (by norm_num : (0:ℝ)<8)) (C:=5*(H.fixed j).C) ?_
  filter_upwards [(D.order (H.fixed j) (t:=t) h hd hδ).filter_mono he.zone,
    (D.sector (b:=b) h le_rfl).filter_mono he.zone,((D.size h le_rfl).eventually_ge_atTop j).filter_mono he.zone,
    (h.band.higher (Fin.zero_le t)).mem.filter_mono he.zone] with x hx hz hv hy
  have hf := H.freeze hz (hg (h.subset hy)) hv hx.1 hx.2
  rw [Pi.sub_apply]
  change ‖_ - smooth t δ _ (T.point ord x)‖ ≤ _
  rw [D.smooth_eq,show ‖(T.point ord x).1 t‖ = _ from (T.modulus_eq _ _).symm]
  exact hf

include ha hg hi hu in
theorem fixed_normal [CompleteSpace Z] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (ht : L.dep t)
    (hr : P.Ready (L.coeff t)) (hb : AnalyticOnNhd ℂ (bg t) J) (ho : IsOpen J') :
    P.Normal (D.fixed H j g t) i.isLt (H.jet j 0 ∘ g) := by
  let k := D.base H.A
  have hk : 0 < k := div_pos (zero_lt_one.trans_le H.large) (half_pos D.pos)
  let δ := (1/4)/k
  have hd : 0 < δ := div_pos (by norm_num) hk
  have hδ : D.base H.A*δ ≤ 1/4 := le_of_eq (mul_div_cancel₀ _ hk.ne')
  have hp := D.supported P (H.fixed j) ha hg ht hr hb hd hδ ho
  have hh := supports_flat (Local.valid (D.fixed_local P H j ha hg le_rfl (hi.trans_lt hu)))
    (fun M hM => D.fixed_freezing P H j ha hg le_rfl (hi.trans_lt hu) ho hM)
    (fun _ => D.fixed_limit P H j ha hg le_rfl) (D.fixed_flat P H j hg hd hδ) hp
  exact climb hh hi (fun _ hk hl => (Local.valid (D.fixed_local P H j ha hg hk.le (hl.trans_lt hu))))
    (fun _ hk hl M hM => D.fixed_freezing P H j ha hg hk.le (hl.trans_lt hu) ho hM)
    (fun _ hk _ _ => D.fixed_limit P H j ha hg hk.le)

end Carrier
end Canvas
end Hilbert16.Flags.Layout
