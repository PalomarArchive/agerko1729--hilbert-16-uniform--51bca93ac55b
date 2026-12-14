module

public import Hilbert16.Flags.Intrinsic.RestoredSelection
public import Hilbert16.Flags.Intrinsic.RawJumps
public import Hilbert16.Flags.JointGap

@[expose] public section

/-! Transferring the surplus of restored transitions to the
pivot on an arbitrary pair of adjacent target levels. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d k t a : ℕ} [l.NeBot]
  {L : Layout f l n} {A B p q M : ℝ} {i : Fin (n+1)} {U : Tree n (ι→ℂ) (n+1)}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile n ι} {v : ι→ℂ}
  {φ ψ : β → ℂ → ι→ℂ} {T : L.TargetFamily m B (Y:=ι→ℂ)}
  (h : P.Origin bg y T φ d)
local notation "D" => h.packet ψ t k

def JumpPacket (h : P.Origin bg y T φ d) (A p : ℝ) (U : Tree n (ι→ℂ) (n+1)) :=
  ∃ t k : ℕ,∃ ψ : β→ℂ→ι→ℂ,∃ q > p,p ≤ (t:ℝ) ∧ t ≤ k ∧ k+2 ≤ d ∧
    (∀ᶠ x in m,Contact (k+2) (ψ x) (φ x) (T.place x).re) ∧ (h.packet ψ t k).Jumps bg B A q U

variable (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → bg j (star u)=star (bg j u))
  (hA : 0 ≤ A) (hp : 2 ≤ p)
include hg hs hA hp

theorem Origin.gap_packet (hr : JumpPacket h A p U) (i : Fin (n+1)) (hi : i ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),P.PivotGap bg T U i (T.overlap A p i δ) := by
  obtain ⟨t,k,ψ,q,hq,hu,ht,hd,hc,hm⟩ := hr
  have hw := h.contains_packet hg hc hd ht hs hA hp hq hu
  have hv := h.raw_packet (t:=t) hg hc hd
  induction i using Fin.cases with
  | zero => exact (hi rfl).elim
  | succ i =>
    obtain ⟨e,he,hj⟩ := hm i
    obtain ⟨η,hη,hh⟩ := ((TestPath.small_parameters one_pos).and hj).exists
    filter_upwards [TestPath.small_parameters (half_pos hη.1)] with δ hδ
    have hw := hw.overlap (i:=i.succ) hδ.1 (hδ.2.trans_lt (half_lt_self hη.1))
    have hl : T.overlap A p i.succ δ ≤ m := inf_le_left.trans inf_le_left
    unfold PivotGap
    rw [show prev i.succ = i.castSucc by apply Fin.ext;rfl]
    refine ⟨e/2,half_pos he,0,?_⟩
    filter_upwards [hw.eventually (hh _ (half_lt_self he)),(hv i.succ).filter_mono hl,
      (hv i.castSucc).filter_mono hl] with x hx hn hp
    simp only [comp_apply] at hn hp
    simp only [Pi.sub_apply,comp_apply,hn,hp] at hx
    rw [zero_sub,← neg_mul];exact hx

theorem PivotGaps.of_packets {bounds : ℝ → ℝ}
    (hr : ∃ d > 0,∀ {β : Type} {m : Filter β} [m.NeBot] {B : ℝ}
      {T : L.TargetFamily m (bounds B) (Y:=ι→ℂ)} {φ : β→ℂ→ι→ℂ}
      (h : P.Origin bg y T φ d),JumpPacket h A p U) :
    P.PivotGaps L bg y A p U bounds := by
  obtain ⟨d,hd,hh⟩ := hr
  refine ⟨d,hd,fun {β m B} T φ h i hi => ?_⟩
  rcases m.eq_or_neBot with hm|hm
  · refine .of_forall fun δ => ⟨1,one_pos,1,?_⟩
    rw [show T.overlap A p i δ = ⊥ from bot_unique ((inf_le_left.trans inf_le_left).trans_eq hm)]
    simp
  exact h.gap_packet hg hs hA hp (hh h) i hi

end Hilbert16.Flags.Layout.Profile
