module

public import Hilbert16.Flags.Intrinsic.RawFlank
public import Hilbert16.Flags.LandingTrial
public import Hilbert16.Flags.ProfilePinning

@[expose] public section

/-! A tested sight on the solved profile is a restriction of
samples on a disc in the preceding independent coordinate. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Profile TargetFamily
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {M A B U p : ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {P : Profile n ι} {X : L.TargetFamily m B («Y»:=ι→ℂ)} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
  {F : (ι→ℂ)→L[ℂ]ℂ} {i : Fin (n+1)} {d k s : ℕ} {φ : β→ℂ→ι→ℂ} {W : Set α}
attribute [local irreducible] sampleBorder Moving.points
local notation "Y" => (ι→ℂ)
local notation "N" => P.step v D
local notation "Z" => X.sweep bg v (X.heightPow s)

def Profile.exposed (P : Profile n ι) (bg : Fin (n+1) → Y → ℂ) (X : L.TargetFamily m B («Y»:=Y))
    (i : Fin (n+1)) (x : β) := (P.regained bg X i x,X.place x)

def Sight.Follows (S : L.Sight bg y i) (P : Profile n ι) (X : L.TargetFamily m B («Y»:=Y)) (A p : ℝ) :=
  ∀ η>0,∀ᶠ δ in 𝓝[>] (0:ℝ),S.inputs δ ≤ map (P.exposed bg X i) (X.part A p i η)

variable {S : L.Sight bg y i}
lemma Sight.Follows.restrict (h : S.Follows P X A p) {Q : L.Sight bg y i}
    (he : ∀ᶠ η in 𝓝[>] (0:ℝ),∀ᶠ δ in 𝓝[>] (0:ℝ),map (P.exposed bg X i) (X.part A p i δ) ≤ Q.inputs η) :
    S.Refines Q := by
  intro R hR
  obtain ⟨η,hη,hq⟩ := (he.and hR).exists
  obtain ⟨δ,hd,hδ⟩ := (eventually_mem_nhdsWithin.and hη).exists
  exact (h δ hd).mono fun _ he => ⟨η,hq,he.trans hδ⟩

theorem Sight.Follows.previous [l.NeBot] (h : S.Follows N X A p)
    (hc : L.FreezeContext M y bg) (hA : 0 ≤ A) (hp : 2 ≤ p) (hs : p ≤ (s:ℝ)) (hd : s ≤ d)
    (hx : (N).Landing bg y X φ d) (ha : ∀ᶠ x in m,X.anchor x ∈ W) (hg : P.PinPulse L bg y B A p d W v D F s) :
    S.Follows P Z A (p+1) := by
  intro η hη
  have hs' : 0<s := Nat.cast_pos.mp (show 0 < (s:ℝ) by linarith)
  obtain ⟨δ,hδ,hh,he⟩ := (eventually_mem_nhdsWithin.and
    (((hx.lower hs' hd).discs_le (v:=v) (i:=i) hc hA hp hs hη).and (hg.test hx ha i))).exists
  have hu : map ((N).exposed bg X i) (X.part A p i δ) ≤ map (P.exposed bg Z i) ((Z).part A (p+1) i η) := by
    intro R hR
    change ∀ᶠ x in X.part A p i δ,(N).exposed bg X i x ∈ R
    have hw : ∀ᶠ x in discs (X.part A p i δ) (X.heightPow s),P.exposed bg Z i x ∈ R := hh hR
    filter_upwards [he,discs.every.mp hw] with x he hw
    rw [Profile.exposed,(he.endpoint he).1]
    exact hw _ he.1.1
  exact (h δ hδ).mono fun _ he => he.trans hu

end Hilbert16.Flags.Layout

namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {r : Option ℝ} {T : L.Moving m A B U p r}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι} {a : α}
  {b : (ι→ℂ) → (ι→ℂ)} {Z : ℕ → β × ℂ → Point n (ι→ℂ)} {k : ℕ} {i : Fin (n+1)} {M : ℝ}
attribute [local irreducible] Moving.points sampleBorder
variable [l.NeBot]

lemma Arrival.follows (h : Arrival T bg y P a b Z k) (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hu : 2≤U)
    (hv : T.MasterTrial y bg i (Z (i.val+1))) : (hv.sight hc hA hu).Follows P h.target A (U+1) := by
  intro η hη
  filter_upwards [TestPath.small_parameters one_pos,TestPath.small_parameters (half_pos hη),h.read i] with δ hd he hr
  have ha := h.active i δ hd η (he.2.trans_lt (half_lt_self hη))
  refine (map_congr ?_).le.trans (map_mono ha)
  filter_upwards [hr] with x hx
  exact Prod.ext hx.eq_of_nhds (congrFun h.place x).symm

lemma DeckArrival.follows {F : SampleSet L bg y} (h : DeckArrival F P b k) (i : Fin (n+1)) :
    (F.H.sight i).Follows P h.target F.A (F.p+1) := by
  intro η hη
  filter_upwards [TestPath.small_parameters (half_pos hη)] with δ hd
  change map (fun x => (F.D.raw bg i x,x.2)) _ ≤ _
  rw [h.read i]
  unfold Profile.exposed
  rw [h.place]
  exact map_mono (h.active i δ η hd.1.le (hd.2.trans_lt (half_lt_self hη)))

end Hilbert16.Flags.RealProfile
