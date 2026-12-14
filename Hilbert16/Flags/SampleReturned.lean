module

public import Hilbert16.Flags.ProfileReturns
public import Hilbert16.Flags.Intrinsic.SelectedChannels

@[expose] public section

/-! Registration of a moving target using exact contact on
a wider raw sample. -/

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

variable {A p R₀ U q δ η : ℝ} {τ : γ→β × ℂ} {T : L.Roaming m A R₀ U q 0}
    {Z : ℕ→β × ℂ→Point n (ι→ℂ)} {b : (ι→ℂ)→ι→ℂ} {s : Filter γ} {t : ℕ}

variable [l.NeBot]
    {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)} {H : Set (L.RaySet bg y)}
local notation "C" => Outward.triple S E H
local notation "G" => Outward.together S E H

variable {D : L.Deck μ ι} {B₀ M : ℝ} {k : ℕ} {x₀ : γ × ℂ→Point n (ι→ℂ)}
attribute [local irreducible] sampleBorder


lemma sample_rises (h : D.Data bg y M A B₀ q d k) {e : Filter (γ × ℂ)}
    (he : ∀ δ>0,e ≤ D.active bg B₀ i A q δ) :
    Tendsto (Complex.re ∘ coord i ∘ D.raw bg i) e atTop := by
  obtain ⟨s,V,⟨Q,K,hQ,hV⟩,_,hv,ht⟩ := h.attests (i:=i)
  obtain ⟨δ,hδ,h₀⟩ := ((TestPath.small_parameters one_pos).and (ht 1 one_pos)).exists
  have h₁ := (he δ hδ.1).trans h₀
  have h₂ := (hV.part_sizes hQ h.analytic h.symmetry h.fixed h.ample (by linarith [h.low] : 2≤q+1) ⟨one_pos,le_rfl⟩ i).1
  exact (h₂.mono_left h₁).congr' ((hv.filter_mono (h₁.trans inf_le_left)).fun_comp (Complex.re ∘ coord i))

theorem sample_returned (hB : B ≤ B₀) (h : D.Data bg y M A B₀ q d k) (hh : h.packet x₀ ∈ S)
    (hv : D.Contains bg X A p q) (ha : D.a = X.anchor)
    (hr : ∀ i,D.raw bg i ∘ X.select =ᶠ[μ] P.regained bg X i)
    (ht : x₀ ∘ X.select =ᶠ[μ] bottom X bg (P.ordinary L bg)) :
    P.Returned bg X y A p S E H := by
  have hu {i s} (hs : Carries X A p i s) (δ : ℝ) (hd : 0 < δ) :
      map X.select s ≤ D.active bg B₀ i A q δ :=
    ((hv i _ _ (half_pos hd) (half_lt_self hd)).mono_left (hs _ (half_pos hd))).mono_right (active_longer hB)
  have hl {i s} (hs : Carries X A p (prev i) s) :
      D.previous bg x₀ i ∘ X.select =ᶠ[s] P.lowerAt bg X i := by
    unfold previous lowerAt
    split
    · exact ht.filter_mono hs.base
    exact (hr _).filter_mono hs.base
  constructor
  · intro i
    refine ⟨h.sight i,.inl (.inr ⟨h.packet x₀,hh,rfl⟩),?_⟩
    filter_upwards [TestPath.small_parameters one_pos] with δ hd
    filter_upwards [TestPath.small_parameters (half_pos hd.1)] with η hη
    intro R hR
    change ∀ᶠ x in D.active bg B₀ i A q δ,(D.raw bg i x,x.2)∈R at hR
    change ∀ᶠ x in X.part A p i η,(P.regained bg X i x,X.place x)∈R
    have hm := (hv i η δ hη.1 (hη.2.trans_lt (half_lt_self hd.1))).mono_right (active_longer hB)
    filter_upwards [hm.eventually hR,(hr i).filter_mono (show X.part A p i η ≤ μ from inf_le_left)] with x hx he
    rw [←he];exact hx
  · intro i s hs hs' _
    have hj := sample_rises h (hu hs)
    have he : (h.packet x₀).trace i (map X.select s) hj ∈ Outward.allSamples S E H i :=
      .inl (.inl ⟨_,hh,_,hj,fun δ hd => le_inf (hu hs δ hd) (hu hs' δ hd),rfl⟩)
    refine ((Outward.enters he).comp tendsto_map).congr' ?_
    filter_upwards [(hr i).filter_mono hs.base,hl hs'] with x hb he
    change TracePoint.mk ((D.raw bg i ∘ X.select) x) ((D.previous bg x₀ i ∘ X.select) x) (D.a x,X.place x) = _
    rw [ha,hb,he];rfl
  · intro i s hs hs' _ hr' hz
    have hj := sample_rises h (hu hs)
    have hz' : L.SingleBorder y bg i false (map (D.raw bg i) (map X.select s)) := by
      rwa [map_map,map_congr ((hr i).filter_mono hs.base)]
    have hv : D.Inward bg y B₀ A q i (map X.select s) :=
      ⟨fun δ hd => le_inf (hu hs δ hd) (hu hs' δ hd),hz'.le⟩
    refine ⟨D.junction bg x₀ i (map X.select s) hj,
      ⟨.inl (.inl (.inr ⟨h.packet x₀,hh,i,rfl,_,hj,hv,rfl⟩)),i,rfl,false,hz'⟩,?_⟩
    intro R hR
    change ∀ᶠ x in s,(coord i ((D.raw bg i ∘ X.select) x),(D.raw bg i ∘ X.select) x,(D.previous bg x₀ i ∘ X.select) x)∈R at hR
    change ∀ᶠ x in s,(coord i (P.regained bg X i x),P.regained bg X i x,P.lowerAt bg X i x)∈R
    filter_upwards [hR,(hr i).filter_mono hs.base,hl hs'] with x hx hb ha
    rwa [hb,ha] at hx

end Hilbert16.Flags.Layout.Profile

