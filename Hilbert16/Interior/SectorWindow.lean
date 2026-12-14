module

public import Hilbert16.Interior.SectorFreezeInner
public import Hilbert16.Interior.SectorGuard
public import Hilbert16.Interior.SectorFixed
public import Hilbert16.Interior.SectorAmplitude

@[expose] public section

/-! # Inner lateral series on the interval of levels before its first release -/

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

structure Window (r t : Fin (n+1)) (ρ : ℝ) where
  high : L.dep r
  peak : t < r
  start : L.child r ≤ t
  pos : 0 < ρ
  slow : s ≤ 1
  X : P.Amplitude
  head : X.j ≤ t
  arg : Point n Y → ℂ
  tag : Point n Y → Bool
  mode : Mode J t b arg tag
  g : Y → Z
  analytic : AnalyticOnNhd ℂ g J
  maps : MapsTo g J J'
  shape : ∀ {i : Fin (n+1)},t ≤ i → i < r →
    ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → P.SafeBook A →
        ∀ᶠ x in T.points 0 (T.zone i), let w := T.point ord x
        arg w ∈ (half (tag w) b).region ∧ 1 ≤ ‖arg w‖ ∧ Envelope s (ρ*T.modulus r x+1) (arg w) (X.value w)
  hol : ∀ {i : Fin (n+1)},t ≤ i → i < r →
    ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → P.SafeBook A →
        ∀ᶠ x in T.points 0 (T.annulus i),∀ j,
          AnalyticAt ℂ (T.loose (fun w => H.fn (tag w) j (arg w,g w.2)) x.1) (x.2,ord x)

theorem envelope_le {v u : ℝ} {z x : ℂ} (h : Envelope s u z x) (hu : v ≤ u) : Envelope s v z x :=
  ⟨h.small,fun j hj => h.growth j (hj.trans_le hu)⟩

namespace Window
variable {P H} (D : P.Window H r t ρ) (hi : t ≤ i) (hr : i < r) (ha : 0 ≤ a)

def coeff (j : ℕ) (w : Point n Y) := H.fn (D.tag w) j (D.arg w,D.g w.2)
def term (j : ℕ) (w : Point n Y) := D.X.value w ^ j * D.coeff j w
def gate (a : ℝ) (w : Point n Y) := ρ*‖w.1 r‖-a
def value (a : ℝ) (w : Point n Y) := H.read (D.tag w) (gate (r:=r) (ρ:=ρ) a w) (D.arg w) (D.X.value w) (D.g w.2)

include D hi hr
lemma large (a : ℝ) (T : L.Moving m A B U p) :
    Tendsto (fun x => gate (r:=r) (ρ:=ρ) a (T.point ord x)) (T.points 0 (T.zone i)) atTop := by
  have h := (T.modulus_large D.high (D.start.trans hi) hr 0).const_mul_atTop D.pos
  simpa only [gate,Moving.point,T.modulus_eq,sub_eq_add_neg] using h.atTop_add (tendsto_const_nhds (x:= -a))

include ha in
lemma range (h : T.Inputs bg J K ord) (hA : P.SafeBook A) :
    ∀ᶠ x in T.points 0 (T.zone i), let w := T.point ord x
        D.arg w ∈ (half (D.tag w) b).region ∧ 1 ≤ ‖D.arg w‖ ∧
          Envelope s (gate (r:=r) (ρ:=ρ) a w) (D.arg w) (D.X.value w) ∧ D.g (ord x) ∈ J' := by
  filter_upwards [D.shape hi hr T h hA,(h.band.higher (Fin.zero_le i)).mem] with x hx hy
  exact ⟨hx.1,hx.2.1,envelope_le hx.2.2 (by rw [gate,T.modulus_eq]; exact (sub_le_self _ ha).trans (le_add_of_nonneg_right zero_le_one)),
    D.maps (h.subset hy)⟩

lemma charged : P.Charged r i ρ D.term H.B := by
  intro β m _ A B U p T ord K h hA
  have he := T.annulus_zone i 0
  filter_upwards [D.hol hi hr T h hA,(D.X.analytic h (D.head.trans hi)).filter_mono he,
    (D.shape hi hr T h hA).filter_mono he,(h.band.higher (Fin.zero_le i)).mem.filter_mono he] with x hf hv hz hy j hj
  exact ⟨(hv.fun_pow j).mul (hf j),H.piece_bound hz.2.2 hz.1 (D.maps (h.subset hy)) j (lt_add_of_le_of_pos hj zero_lt_one)⟩

include ha
lemma valid [CompleteSpace Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] : P.Valid i (D.value a) :=
  guard_valid D.high (D.start.trans hi) hr D.pos ha H.pos.le (D.charged hi hr)

lemma frozen [CompleteSpace Z] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (ho : IsOpen J') (hb : AnalyticOnNhd ℂ (bg r) J) : P.Frozen i (D.value a) := by
  intro M hM
  exact D.X.inner_freezing H hi hr D.high (D.start.trans hi) (D.head.trans hi) D.pos D.slow ha D.mode
    D.analytic D.maps ho hb hM (D.shape hi hr)

lemma limit {c : Y → ℂ} (hl : P.Converges i (D.coeff 0) c) : P.Converges i (D.value a) c := by
  intro β m _ A B U p T ord K h hA l hl' y hy ho
  have he := hl'.trans (T.annulus_zone i 0)
  have hu := (D.range hi hr ha h hA).filter_mono he
  exact H.inner_limit D.slow (hu.mono fun _ hx => hx.1) (hu.mono fun _ hx => hx.2.2.2)
    (hu.mono fun _ hx => hx.2.2.1) ((D.large hi hr a T).mono_left he) (hu.mono fun _ hx => hx.2.1)
    ((D.X.limit h hA (D.head.trans hi)).mono_left he) (hl T h hA hl' hy ho)

end Window
end Canvas
end Hilbert16.Flags.Layout
