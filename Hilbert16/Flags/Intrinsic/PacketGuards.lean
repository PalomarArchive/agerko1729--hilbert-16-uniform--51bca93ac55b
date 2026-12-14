module

public import Hilbert16.Flags.Intrinsic.RestoredSelection
public import Hilbert16.Flags.JointAccuracy

@[expose] public section

/-! A restored family supplies the guarded responses and
the velocity bound at independent target requests. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck DiscEstimate Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d k t a : ℕ} [l.NeBot]
  {L : Layout f l n} {A B p q M : ℝ} {i : Fin (n+1)} {U : Tree n (ι→ℂ) (n+1)}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile n ι} {v : ι→ℂ}
  {φ ψ : β → ℂ → ι→ℂ} {T : L.TargetFamily m B (Y:=ι→ℂ)}
  (h : P.Origin bg y T φ d)
local notation "D" => h.packet ψ t k

variable {W : L.Deck m ι}

def Checked (P : Profile n ι) (W : L.Deck m ι) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (y : ι→ℝ) (B A p : ℝ) (v : ι→ℂ) (U : Tree n (ι→ℂ) (n+1)) :=
  ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),
    (∃ H : Site L i (W.raw bg i) Prod.snd (W.active bg B i A p δ),Active H bg (lift y)) ∧
    (P.step v U).Guarded L bg i (W.raw bg i) Prod.snd (W.active bg B i A p δ) ∧
    ∃ C ≥ (0:ℝ),∀ᶠ x in W.active bg B i A p δ,‖P.speed L bg i v (W.raw bg i x)‖ ≤ C

theorem Checked.of_deck (H : W.Data bg y M A B p d k)
    (hr : ∀ i,∀ᶠ δ in 𝓝[>] (0:ℝ),
      (P.step v U).Guarded L bg i (W.raw bg i) Prod.snd (W.active bg B i A p δ) ∧
      ∃ C ≥ (0:ℝ),∀ᶠ x in W.active bg B i A p δ,‖P.speed L bg i v (W.raw bg i x)‖ ≤ C) :
    P.Checked W bg y B A p v U := fun i => H.site.and (hr i)

def CheckedPacket (h : P.Origin bg y T φ d) (A p : ℝ) (v : ι→ℂ) (U : Tree n (ι→ℂ) (n+1)) :=
  ∃ t k : ℕ,∃ ψ : β→ℂ→ι→ℂ,∃ q > p,p ≤ (t:ℝ) ∧ t ≤ k ∧ k+2 ≤ d ∧
    (∀ᶠ x in m,Contact (k+2) (ψ x) (φ x) (T.place x).re) ∧ P.Checked (h.packet ψ t k) bg y B A q v U

omit [l.NeBot] in
theorem Guarded.bot {z : β → Point n (ι→ℂ)} {u : β → ℂ} : P.Guarded L bg i z u ⊥ := by
  induction P with
  | empty => trivial
  | step _ _ _ ih =>
    exact ⟨ih,⟨.holo (fun _ => 0),fun _ => ⟨1,one_pos,1,by simp⟩⟩,1,(DiscEstimate.window one_ne_zero).some,by simp⟩

omit [l.NeBot] in
theorem Inspected.bot (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y)) : P.Inspected bg T i v U y ⊥ := by
  refine ⟨⟨⟨tendsto_bot,fun _ => by simp⟩,⟨by simp,fun _ _ => ⟨0,by simp⟩,tendsto_bot,hg⟩⟩,Guarded.bot,0,le_rfl,by simp⟩

variable (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → bg j (star u)=star (bg j u))
  (hA : 0 ≤ A) (hp : 2 ≤ p)
include hg hs hA hp

theorem Origin.checked_packet (hr : CheckedPacket h A p v U) (i : Fin (n+1)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),P.Inspected bg T i v U y (T.part A p i δ) := by
  obtain ⟨t,k,ψ,q,hq,hu,ht,hd,hc,hm⟩ := hr
  have hw := h.contains_packet hg hc hd ht hs hA hp hq hu
  have hv := h.raw_packet (t:=t) hg hc hd i
  obtain ⟨η,hη,⟨H,hh⟩,hg',C,hC,hb⟩ := ((TestPath.small_parameters one_pos).and (hm i)).exists
  filter_upwards [TestPath.small_parameters (half_pos hη.1)] with δ hδ
  have he := hw i δ η hδ.1 (hδ.2.trans_lt (half_lt_self hη.1))
  have hv := hv.filter_mono (show T.part A p i δ ≤ m from inf_le_left)
  refine ⟨⟨_,reindex_active he hv .rfl hh⟩,Guarded.reindex he hv .rfl hg',C,hC,?_⟩
  filter_upwards [he.eventually hb,hv] with x hx hv
  rw [← hv];exact hx

theorem Revisits.of_packets {bounds : ℝ → ℝ}
    (hr : ∃ d > 0,∀ {β : Type} {m : Filter β} [m.NeBot] {B : ℝ}
      {T : L.TargetFamily m (bounds B) (Y:=ι→ℂ)} {φ : β→ℂ→ι→ℂ}
      (h : P.Origin bg y T φ d),CheckedPacket h A p v U) :
    P.Revisits L bg y A p v U bounds := by
  obtain ⟨d,hd,hh⟩ := hr
  refine ⟨d,hd,fun {β m B} T φ h i => ?_⟩
  rcases m.eq_or_neBot with hm|hm
  · exact .of_forall fun δ => by
      rw [show T.part A p i δ = ⊥ from bot_unique (inf_le_left.trans_eq hm)]
      exact Inspected.bot hg
  exact h.checked_packet hg hs hA hp (hh h) i

end Hilbert16.Flags.Layout.Profile
