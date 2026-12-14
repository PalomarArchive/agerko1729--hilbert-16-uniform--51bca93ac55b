module

public import Hilbert16.Flags.Intrinsic.RestoredSelection
public import Hilbert16.Flags.Intrinsic.RawSpans
public import Hilbert16.Flags.JointAccuracy

@[expose] public section

/-! The residual of a pivot vanishes to any prescribed
order in the angular height whenever an interpolating
restored deck has sufficiently many seam jets. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck DiscEstimate
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d k t a : ℕ} [l.NeBot]
  {L : Layout f l n} {A B p q M : ℝ} {i : Fin (n+1)} {U : Tree n (ι→ℂ) (n+1)}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} {P : Profile n ι} {v : ι→ℂ}
  {φ ψ : β → ℂ → ι→ℂ} {T : L.TargetFamily m B (Y:=ι→ℂ)}
  (h : (P.step v U).Origin bg y T φ d)
local notation "D" => h.previous.packet ψ t k

def MeasuredPacket (h : (P.step v U).Origin bg y T φ d) (A p : ℝ) (a : ℕ) :=
  ∃ t k : ℕ,∃ ψ : β→ℂ→ι→ℂ,∃ q > p,p ≤ (t:ℝ) ∧ t ≤ k ∧ a ≤ k ∧ k+2 ≤ d ∧
    (∀ᶠ x in m,Contact (k+2) (ψ x) (φ x) (T.place x).re) ∧
    (∀ᶠ x in m,AnalyticAt ℂ (U.root ∘ L.jointPoint bg (T.anchor x)) (((T.place x).re:ℂ),φ x (T.place x).re)) ∧
    (h.previous.packet ψ t k).Measured bg B A q U

variable (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ u in 𝓝 (lift y),∀ j,L.dep j → bg j (star u)=star (bg j u))
  (hA : 0 ≤ A) (hp : 2 ≤ p)
include hg hs hA hp

theorem Origin.measured (hr : MeasuredPacket h A p a) (i : Fin (n+1)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ᶠ x in T.part A p i δ,
      ‖(U.centralBranch (i.val+1)).root (P.regained bg T i x)‖ ≤ T.heightPow a x := by
  obtain ⟨t,k,ψ,q,hq,hu,ht,ha,hd,hc,hn,hm⟩ := hr
  let W := h.previous.packet ψ t k
  have hw := h.previous.contains_packet hg hc hd ht hs hA hp hq hu
  have hv := h.previous.raw_packet (t:=t) hg hc hd i
  obtain ⟨η,hη,hh⟩ := ((TestPath.small_parameters one_pos).and (hm i)).exists
  filter_upwards [TestPath.small_parameters (half_pos hη.1)] with δ hδ
  have he := hw i δ η hδ.1 (hδ.2.trans_lt (half_lt_self hη.1))
  have hl : T.part A p i δ ≤ m := inf_le_left
  filter_upwards [he.eventually (hh (a+3) 1 one_pos),hc.filter_mono hl,hn.filter_mono hl,
      hv.filter_mono hl,h.equation.filter_mono hl] with x hx hc hn hv he
  let H := U.root ∘ L.jointPoint bg (T.anchor x)
  have hb : AnalyticAt ℂ (fun z => H (z,ψ x z)) ((T.place x).re:ℂ) :=
    hn.comp_of_eq (analyticAt_id.prod hc.left) (by simp [hc.base])
  have hz := hx _ hb (.of_forall fun u => show H (u,predict t (ψ x) u)=H (u,ψ x u) by rw [predict_axis])
  change W.raw bg i (T.select x) = _ at hv
  have hs : TinySpan (fun z => H (z,ψ x z)) (U.centerRow i (W.raw bg i (T.select x))) (a+3) 1 (T.place x) := hz
  have hh := hc.residual hn he hs (by omega)
  rw [one_mul,hv,← Tree.centralBranch_row] at hh
  exact hh

theorem Residual.of_packets {bounds : ℝ → ℝ}
    (hr : ∀ a,∃ d > 0,∀ {β : Type} {m : Filter β} [m.NeBot] {B : ℝ}
      {T : L.TargetFamily m (bounds B) (Y:=ι→ℂ)} {φ : β→ℂ→ι→ℂ}
      (h : (P.step v U).Origin bg y T φ d),MeasuredPacket h A p a) :
    P.Residual L bg y A p v U bounds := by
  intro a
  obtain ⟨d,hd,hh⟩ := hr a
  refine ⟨d,hd,fun {β m B} T φ h i => ?_⟩
  rcases m.eq_or_neBot with hm|hm
  · exact .of_forall fun δ => by rw [show T.part A p i δ = ⊥ from bot_unique (inf_le_left.trans_eq hm)];simp
  exact h.measured hg hs hA hp (hh h) i

end Hilbert16.Flags.Layout.Profile
