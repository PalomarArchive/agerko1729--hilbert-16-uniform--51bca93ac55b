module

public import Hilbert16.Interior.SectorWindow

@[expose] public section

/-! # First release at the head of the effective slow charge -/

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

variable {P H}
lemma Flat.self (V : Point n Y → ℂ) : P.Flat t V V := by
  intro β m _ A B U p T ord K h hA edge he d
  exact ⟨0,Eventually.of_forall fun _ => by simp [Real.exp_nonneg]⟩

namespace Window
variable (D : P.Window H r t ρ) (ha : 0 ≤ a) (hc : D.X.j = t) (F : ℕ → Point n Y → ℂ)
    (hF : ∀ j,P.Flat t (D.coeff j) (F j))

def piece (j : ℕ) (w : Point n Y) := D.X.unit w.2 ^ j * F j w

lemma partial_eq (N : ℕ) (w : Point n Y) :
    partialRead N D.X.c (D.piece F) w = ∑ j ∈ Finset.range N,D.X.value w^j*F j w := by
  simp only [partialRead,piece,Amplitude.value,mul_pow,mul_assoc]

include ha hc in
lemma direct : P.Approx (D.value a) (D.piece D.coeff) t D.X.c := by
  intro d N hd _ β m _ A B U p T ord K h hA edge he
  obtain ⟨M,hM,hm⟩ := D.X.bound (i:=t) h
  let C := H.B*∑' j,Sector.prices N j
  have hp : 0 ≤ C := mul_nonneg H.pos.le (tsum_nonneg fun j => by unfold prices decay; positivity)
  refine Ready.estimate (ord:=ord) (show Head D.X.c t by simpa only [hc] using D.X.head) D.X.ready hA he hd.le (C:=C*M^N) ?_
  filter_upwards [(D.range le_rfl D.peak ha h hA).filter_mono he.zone,
    ((D.large (ord:=ord) le_rfl D.peak a T).eventually_ge_atTop N).filter_mono he.zone,hm.filter_mono he.zone]
    with x hx hu hm
  let w := T.point ord x
  change ‖D.value a w - partialRead N D.X.c (D.piece D.coeff) w‖ ≤ _
  rw [D.partial_eq]
  have hh := H.suffix hx.2.2.1 hx.1 hx.2.2.2 N hu D.slow hx.2.1
  refine hh.trans ?_
  change C*‖weighted D.X.c w * D.X.unit (ord x)‖^N ≤ C*M^N*‖weighted D.X.c w‖^N
  rw [norm_mul,mul_pow,mul_comm (‖weighted D.X.c w‖^N),← mul_assoc]
  gcongr

include ha hc hF in
lemma approx : P.Approx (D.value a) (D.piece F) t D.X.c := by
  intro d N hd hn β m _ A B U p T ord K h hA edge he
  have hg := D.direct ha hc d N hd hn T h hA he
  have hx := ((D.X.limit h hA D.head).mono_left he.zone).norm
  rw [norm_zero] at hx
  have hh (j : ℕ) : Expansion.Estimate edge (T.re t)
      ((T.eval ord D.X.value)^j*(T.eval ord (D.coeff j)-T.eval ord (F j))) d := by
    refine (hF j T h hA he d).mul_bounded (C:=1) ?_
    filter_upwards [hx.eventually_le_const zero_lt_one] with x hx
    rw [Pi.pow_apply,norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  have hv := hg.add (Expansion.Estimate.sum (s:=Finset.range N) (fun j _ => hh j))
  refine hv.mono (.of_forall fun x => ?_)
  simp only [Pi.sub_apply,Pi.add_apply,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,Moving.eval,
    D.partial_eq,mul_sub,Finset.sum_sub_distrib,sub_add_sub_cancel,le_refl]

variable [CompleteSpace Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    {c : ℕ → Y → ℂ} (hk : ∀ j,P.Normal (F j) t.isLt.le (c j))
    (hl : ∀ i,t ≤ i → i < r → P.Converges i (D.coeff 0) (c 0))
include ha hc hF hk hl in
theorem release_at [CompleteSpace Z] (ho : IsOpen J') (hB : AnalyticOnNhd ℂ (bg r) J) : P.Normal (D.value a) r.isLt.le (c 0) := by
  have hv : P.Normal (D.value a) t.isLt (c 0) := by
    refine Approx.supports (show Head D.X.c t by simpa only [hc] using D.X.head) (D.approx ha hc F hF) (D.valid le_rfl D.peak ha)
      (D.frozen le_rfl D.peak ha ho hB)
      (fun _ => D.limit le_rfl D.peak ha (hl _ le_rfl D.peak)) ?_
    intro j
    have hu := Normal.combine (P.ordinary D.X.hol t.isLt.le) (hk j)
      (F:=fun x => x.1^j*x.2) (fun _ _ => (analyticAt_fst.fun_pow j).mul analyticAt_snd)
    refine hu.change (fun _ => trivial) ?_
    rintro ⟨rfl,_⟩
    simp
  have hr := ((Fin.zero_le t).trans_lt D.peak).ne'
  exact (climb hv (le_prev D.peak) (fun _ h₁ h₂ => D.valid h₁.le (h₂.trans_lt (prev_lt hr)) ha)
    (fun _ h₁ h₂ => D.frozen h₁.le (h₂.trans_lt (prev_lt hr)) ha ho hB)
    (fun _ h₁ h₂ _ => D.limit h₁.le (h₂.trans_lt (prev_lt hr)) ha (hl _ h₁.le (h₂.trans_lt (prev_lt hr))))).lower hr

end Window
end Canvas
end Hilbert16.Flags.Layout
