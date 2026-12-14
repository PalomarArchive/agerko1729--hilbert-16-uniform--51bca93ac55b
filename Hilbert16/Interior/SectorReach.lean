module

public import Hilbert16.Interior.SectorWindow
public import Hilbert16.Interior.SectorOperation

@[expose] public section

/-! # The amplitude and the two clocks control an entire lateral series -/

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

namespace Amplitude
variable {P} (X : P.Amplitude) {Z' : Point n Y → ℂ}

def Proportion (r : Fin (n+1)) (ρ s : ℝ) (z : Point n Y → ℂ) :=
  ∀ w ∈ L.proper bg,w.2 ∈ J → ‖X.value w‖ ≤ 8*Real.exp (s*(Real.log ‖z w‖-Real.log (2*ρ*‖w.1 r‖)))

theorem enclose (hx : X.Proportion r ρ s Z') (hs : 0 ≤ s) (hp : 0 < ρ)
    (hh : L.dep r) (hc : L.child r ≤ i) (hi : i < r) (hj : X.j ≤ i)
    (h : T.Inputs bg J K ord) (hA : P.SafeBook A) (hz : ∀ᶠ x in T.points 0 (T.zone i),1 ≤ ‖T.eval ord Z' x‖) :
    ∀ᶠ x in T.points 0 (T.zone i), Envelope s (ρ*T.modulus r x+1) (T.eval ord Z' x) (T.eval ord X.value x) := by
  have hu := (T.modulus_large hh hc hi 0).const_mul_atTop hp
  have hb := (X.limit h hA hj).norm
  rw [norm_zero] at hb
  filter_upwards [hz,hu.eventually_ge_atTop 1,hb.eventually_le_const (by norm_num : (0:ℝ)<8),
    h.proper.filter_mono (T.zone_le (Fin.zero_le i) 0),(h.band.higher (Fin.zero_le i)).mem] with x hz hu hb he hy
  have hp : 0 < ρ*T.modulus r x+1 := by linarith
  refine Envelope.inner hs (zero_lt_one.trans_le hz) hp hb ((hx _ he (h.subset hy)).trans ?_)
  change 8*Real.exp (s*(Real.log ‖T.eval ord Z' x‖-Real.log (2*ρ*‖T.Z r x‖))) ≤ _
  rw [← T.modulus_eq]
  gcongr
  linarith

end Amplitude

variable {P} (X : P.Amplitude) (hr : L.dep r) (ht : t < r) (hj : L.child r ≤ t) (hp : 0 < ρ)
    (hs : 0 ≤ s) (hu : s ≤ 1) (hk : X.j ≤ t) (ha : AnalyticOnNhd ℂ g J) (hg : MapsTo g J J')

def Window.moving (D : Carrier J) {v : Fin (n+1)} (hv : v ≤ t) (he : X.Proportion r ρ s (D.arg v)) :
    P.Window H r t ρ where
  high := hr
  peak := ht
  start := hj
  pos := hp
  slow := hu
  X := X
  head := hk
  arg := D.arg v
  tag := Tree.sign
  mode := Or.inl ⟨v,hv,D,rfl,rfl⟩
  g := g
  analytic := ha
  maps := hg
  shape := by
    intro i h₁ h₂ β m _ A B U p T ord K h hA
    have hz := (D.size h (hv.trans h₁)).eventually_ge_atTop 1
    have hw := X.enclose he hs hp hr (hj.trans h₁) h₂ (hk.trans h₁) h hA hz
    exact (D.sector h (hv.trans h₁)).and (hz.and hw)
  hol := by
    intro i h₁ h₂ β m _ A B U p T ord K h hA
    exact D.fixed_hol H ha hg (hv.trans h₁) (h₂.trans_le (Fin.le_last _)) h

def Window.bounded (e : Bool) (F : Y → ℂ) (hf : AnalyticOnNhd ℂ F J)
    (hv : ∀ y ∈ J,F y ∈ (half e b).region ∧ 1 ≤ ‖F y‖) (he : X.Proportion r ρ s (F ∘ Prod.snd)) :
    P.Window H r t ρ where
  high := hr
  peak := ht
  start := hj
  pos := hp
  slow := hu
  X := X
  head := hk
  arg := F ∘ Prod.snd
  tag := fun _ => e
  mode := Or.inr ⟨F,e,rfl,rfl,hf,hv⟩
  g := g
  analytic := ha
  maps := hg
  shape := by
    intro i h₁ h₂ β m _ A B U p T ord K h hA
    have hz := (h.band.higher (Fin.zero_le i)).mem.mono fun _ hx => hv _ (h.subset hx)
    have hw := X.enclose he hs hp hr (hj.trans h₁) h₂ (hk.trans h₁) h hA (hz.mono fun _ hx => hx.2)
    exact (hz.and hw).mono fun _ hx => ⟨hx.1.1,hx.1.2,hx.2⟩
  hol := by
    intro i h₁ h₂ β m _ A B U p T ord K h hA
    filter_upwards [(h.band.higher (Fin.zero_le i)).mem.filter_mono (T.annulus_zone i 0)] with x hx j
    have hy := h.subset hx
    have he := H.hol e j (F (ord x),g (ord x)) ⟨(hv _ hy).1,hg hy⟩
    exact (he.comp_of_eq ((hf _ hy).prod (ha _ hy)) rfl).comp_of_eq analyticAt_snd rfl

end Canvas
end Hilbert16.Flags.Layout
