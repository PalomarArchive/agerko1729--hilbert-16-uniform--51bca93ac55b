module

public import Hilbert16.Interior.SectorColumn
public import Hilbert16.Interior.SectorLastCharge

@[expose] public section

/-! # Release of the inverse clock ahead of its slow charge -/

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

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {J' : Set Z} {g : Y → Z}
    {b s δ ρ a : ℝ} (H : Row J' b s)

variable [l.NeBot] {P H}
namespace Window
variable (D : P.Window H r t ρ) (ha : 0 ≤ a) (E : Carrier J) (he : D.arg = E.arg t)
    (hd : L.dep t) (hbuf : ∀ {A},P.SafeBook A → L.GapBuffer A)
    (hp : 0 < δ) (hδ : E.base H.A*δ ≤ 1/4)

include D hd hbuf hp in
lemma gate_over (h : T.Inputs bg J K ord) (hA : P.SafeBook A) :
    ∀ᶠ x in T.points 0 (T.zone t),δ*T.modulus t x ≤ gate (r:=r) (ρ:=ρ) a (T.point ord x) := by
  obtain ⟨M,hM⟩ := h.control
  have hu := (T.modulus_large D.high D.start D.peak 0).const_mul_atTop (half_pos D.pos)
  filter_upwards [T.relative_modulus (P.positive hA) (hbuf hA) hM D.high hd D.peak D.start
    (div_pos (half_pos D.pos) hp) 0,hu.eventually_ge_atTop a] with x hx hu
  rw [div_mul_eq_mul_div,le_div_iff₀ hp] at hx
  change _ ≤ ρ*‖T.Z r x‖-a
  rw [← T.modulus_eq]
  linarith

include ha he hd hbuf hp hδ in
theorem clock_flat (hV : ∀ w,w.2 ∈ J → ‖D.X.value w‖ < 1 → V w = E.column H D.g t δ w (D.X.value w)) :
    P.Flat t (D.value a) V := by
  intro β m _ A B U p T ord K h hA edge hc d
  have h₀ := (D.X.limit h hA D.head).norm
  rw [norm_zero] at h₀
  refine border_exp hc (div_pos hp (by norm_num : (0:ℝ)<8)) (C:=18*H.B) ?_
  filter_upwards [(D.range le_rfl D.peak ha h hA).filter_mono hc.zone,(h₀.eventually_lt_const zero_lt_one).filter_mono hc.zone,
    (E.order (H.fixed 0) (t:=t) h hp hδ).filter_mono hc.zone,(D.gate_over (a:=a) hd hbuf hp h hA).filter_mono hc.zone,
    (h.band.higher (Fin.zero_le t)).mem.filter_mono hc.zone] with x hx h₀ hO hg hy
  change ‖D.value a (T.point ord x) - V (T.point ord x)‖ ≤ _
  rw [hV _ (h.subset hy) h₀,Carrier.column,← he,show ‖(T.point ord x).1 t‖ = _ from (T.modulus_eq _ _).symm]
  rw [← he] at hO
  exact H.collect hx.2.2.1 hx.1 hx.2.2.2 hO.1 hO.2 hg

include ha he hd hbuf in
theorem clock_release [CompleteSpace Z] [CompleteSpace Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (ho : IsOpen J') (hu : D.tag = Tree.sign) (hc : D.X.j < t)
    (hr : P.Ready (L.coeff t)) (hb : AnalyticOnNhd ℂ (bg t) J) (hB : AnalyticOnNhd ℂ (bg r) J) :
    P.Normal (D.value a) r.isLt.le (H.jet 0 0 ∘ D.g) := by
  have hl (v) (h₁ : t ≤ v) (h₂ : v < r) : P.Converges v (D.value a) (H.jet 0 0 ∘ D.g) := by
    refine D.limit h₁ h₂ ha ?_
    rw [show D.coeff 0 = E.fixed H 0 D.g t by funext x; rw [coeff,he,hu]; rfl]
    exact E.fixed_limit P H 0 D.analytic D.maps h₁
  let k := E.base H.A
  have hk : 0 < k := div_pos (zero_lt_one.trans_le H.large) (half_pos E.pos)
  let δ := (1/4)/k
  have hp : 0 < δ := div_pos (by norm_num) hk
  have hδ : E.base H.A*δ ≤ 1/4 := le_of_eq (mul_div_cancel₀ _ hk.ne')
  have hj := ((Fin.zero_le _).trans_lt hc).ne'
  obtain ⟨W,hw,hV⟩ := E.assigned H ho D.analytic D.maps hd hr hb hp hδ ((D.X.normal (le_prev hc)).lower hj)
  have hv := supports_flat (D.valid le_rfl D.peak ha)
      (D.frozen le_rfl D.peak ha ho hB) (fun _ => hl t le_rfl D.peak)
    (D.clock_flat ha E he hd hbuf hp hδ hV) hw
  have hr := ((Fin.zero_le t).trans_lt D.peak).ne'
  exact (climb hv (le_prev D.peak) (fun _ h₁ h₂ => D.valid h₁.le (h₂.trans_lt (prev_lt hr)) ha)
    (fun _ h₁ h₂ => D.frozen h₁.le (h₂.trans_lt (prev_lt hr)) ha ho hB)
    (fun _ h₁ h₂ _ => hl _ h₁.le (h₂.trans_lt (prev_lt hr)))).lower hr

end Window
end Canvas
end Hilbert16.Flags.Layout
