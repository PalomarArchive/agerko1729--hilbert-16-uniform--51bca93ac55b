module

public import Hilbert16.Flags.Spans.Traversal
public import Hilbert16.Flags.ContactError
public import Hilbert16.Flags.Intrinsic.DeckCoverage

@[expose] public section

/-! Vertical Taylor bounds at the independent points of a
deck, using any analytic continuation of its real axis. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ}
  {A B C M p q U r ε δ η R : ℝ} {d k t : ℕ} {i : Fin (n+1)}
  {T : L.Roaming m A R U q 0}
  {J : Set (ι→ℂ)} {base : β × ℂ → Point n (ι→ℂ)} {V : Tree n (ι→ℂ) (n+1)}
local notation "X" => D.route bg ε base

def Measured (D : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (C A r : ℝ) (V : Tree n (ι→ℂ) (n+1)) :=
  ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N : ℕ,∀ ρ > 0,∀ᶠ x in D.active bg C i A r δ,∀ g : ℂ → ℂ,
    AnalyticAt ℂ g (x.2.re:ℂ) →
    (∀ᶠ u : ℝ in 𝓝 x.2.re,V.root (L.jointPoint bg (D.a x.1) (u,D.seed x.1 u)) = g u) →
    TinySpan g (V.centerRow i (D.raw bg i x)) N ρ x.2

variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (H : D.Data bg y M A B p d k)
  (G : D.Bounds bg y A B p U ε d) (hC : C ≤ B) (hR : R ≤ B)
  (hr : 2 ≤ r) (hq : r < q) (hd : r ≤ (d:ℝ)) (hs : ∀ᶠ x in m,T.stage t x ≤ -C)
  (he : ε ∈ Ioc (0:ℝ) (1/5))
include h H G hC hR hr hq hd hs he

theorem Bounds.measured (hp : T.Spans X t V 0) : D.Measured bg C A r V := by
  intro i
  obtain ⟨η,hη,hu,ha⟩ := ((TestPath.small_parameters one_pos).and ((hp i).and (G.read h hR H (i:=i)))).exists
  filter_upwards [TestPath.small_parameters (half_pos hη.1)] with δ hδ N ρ hρ
  have hh := G.guarded (i:=i) h H hC hr hq hd hs hδ.1.le (hδ.2.trans_lt (half_lt_self hη.1)) hη
  have hl := hh.trans (T.later (Nat.zero_le _))
  have hx := (hl.trans (T.active_zone i η 0)).trans (h.late hR)
  filter_upwards [(hu N ρ hρ).filter_mono hh,ha.filter_mono hl,(H.axis he).filter_mono hx] with x hu ha hx g hg he
  change (X (i.val+1)) x = D.raw bg i x at ha
  rw [ha,sub_zero] at hu
  refine TinySpan.transfer hu hg ?_
  filter_upwards [(hx (n+1)).2,he] with u hu he
  change V.root (L.jointPoint bg (D.a x.1) (u,D.shift bg ε (n+1) x.1 u))-0 = g u
  change D.shift bg ε (n+1) x.1 u = D.seed x.1 u at hu
  rw [hu,sub_zero,he]

end Hilbert16.Flags.Layout.Deck
