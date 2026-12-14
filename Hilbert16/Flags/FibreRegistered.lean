module

public import Hilbert16.Flags.ProfileReturns

@[expose] public section

/-! Every carried target of a registered fixed trajectory
is represented both on the active sights and on the two
transition filters. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Deck RealProfile
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {μ : Filter γ}
    {n d k r : ℕ} {f : Frame α} {L : Layout f l n} {B : ℝ} {y : ι→ℝ}
    {P : Profile n ι} {bg : Fin (n+1)→(ι→ℂ)→ℂ} {φ : γ→ℂ→ι→ℂ} {g : α→ℂ × (ι→ℂ)→ι→ℂ}
    {X : L.TargetFamily μ B («Y»:=ι→ℂ)} {a : α} {i : Fin (n+1)}
local notation "Y" => (ι→ℂ)
local notation "z" => TargetFamily.place X
local notation "θ" => TargetFamily.anchor X
local notation "u" => Complex.re ∘ z
local notation "w" => TargetFamily.ord X

variable {A p R₀ U q δ η : ℝ} {T : L.Roaming m A R₀ U q 0}
    {Z : ℕ→β × ℂ→Point n (ι→ℂ)} {b : (ι→ℂ)→ι→ℂ} {s : Filter γ} {t : ℕ}

variable [l.NeBot]
    {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)} {H : Set (L.RaySet bg y)}
local notation "C" => Outward.triple S E H
local notation "G" => Outward.together S E H

attribute [local irreducible] sampleBorder
variable {V : L.RaySet bg y} {τ : γ→V.β × ℂ}
    (h : P.Embeds bg X (P.ordinary L bg) p V.T V.X τ)
    (ha : X.anchor =ᶠ[μ] (fun _ => V.a)) (hV : V ∈ H)
include h


omit [l.NeBot] in
lemma Embeds.previousAt (hs : Carries X V.A p (prev i) s) :
    V.X i.val ∘ τ =ᶠ[s] P.lowerAt bg X i := by
  unfold lowerAt
  split
  · subst i;exact h.terminal.filter_mono hs.base
  exact h.lower (by assumption) hs

include hV ha
theorem Embeds.returned (h₀ : ¬ Tendsto X.anchor μ l) : P.Returned bg X y V.A p S E H := by
  have he := Outward.triple_right S E H
  constructor
  · intro i
    refine ⟨V.sight i,he.1 i ((V.accepted hV).1 i),?_⟩
    filter_upwards [TestPath.small_parameters one_pos] with δ hd
    filter_upwards [TestPath.small_parameters (half_pos hd.1),h.row i] with η hη hr
    intro R hR
    change ∀ᶠ x in V.T.points 0 (V.T.active i δ),(V.X (i.val+1) x,x.2)∈R at hR
    change ∀ᶠ x in X.part V.A p i η,(P.regained bg X i x,X.place x)∈R
    filter_upwards [(h.active hη.1.le (hη.2.trans_lt (half_lt_self hd.1)) hd.2 i 0).eventually hR,hr] with x hx he
    have ht : (τ x).2=X.place x := congrFun h.place x
    rw [← he,←ht];exact hx
  · intro i s hs hl hm
    have he : V.trace i ∈ Outward.allSamples S E H i := .inr ⟨V,hV,rfl⟩
    refine ((Outward.enters he).comp (h.cross hs hl (fun hz => hm hz h₀) 0)).congr' ?_
    filter_upwards [h.upper hs,h.previousAt hl,ha.filter_mono hs.base] with x hb ha' ha
    change TracePoint.mk ((V.X (i.val+1) ∘ τ) x) ((V.X i.val ∘ τ) x) (V.a,(τ x).2) = _
    rw [hb,ha',show V.a = X.anchor x from ha.symm,show (τ x).2=X.place x from congrFun h.place x];rfl
  · intro i s hs hl hm hr hu
    have ht := h.cross hs hl (fun hz => hm hz h₀) 0
    have hu' : L.SingleBorder y bg i false (map (V.X (i.val+1)) (map τ s)) := by
      rwa [map_map,map_congr (h.upper hs)]
    refine ⟨V.front i (map τ s) ht,he.2 _ (V.front_mem i hV _ ht hu'),?_⟩
    intro R hR
    change ∀ᶠ x in s,(coord i ((V.X (i.val+1) ∘ τ) x),(V.X (i.val+1) ∘ τ) x,(V.X i.val ∘ τ) x)∈R at hR
    change ∀ᶠ x in s,(coord i (P.regained bg X i x),P.regained bg X i x,P.lowerAt bg X i x)∈R
    filter_upwards [hR,h.upper hs,h.previousAt hl] with x hx hb ha
    rwa [hb,ha] at hx

end Hilbert16.Flags.Layout.Profile


