module

public import Hilbert16.Flags.Variations.SingleBorder
public import Hilbert16.Flags.OutwardVisit
public import Hilbert16.Flags.Intrinsic.SelectedChannels

@[expose] public section

/-! Restricting the outer register to individual borders preserves
all required inward, selected and fixed-ray visits. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ}

theorem Moving.MasterTrial.narrow_single [l.NeBot] [m.NeBot] {bg : Fin (n+1) → (ι→ℂ) → ℂ}
    {i : Fin (n+1)} {A U p M : ℝ} {w : Option ℝ} {T : L.Moving m A B U p w}
    {g : β × ℂ → Point n (ι→ℂ)} (h : T.MasterTrial y bg i g) (hc : L.FreezeContext M y bg) (hp : 2 ≤ U) :
    L.SingleBorder y bg i false (map g (T.narrow i 0)) := by
  obtain ⟨P,X,hP,⟨_,_,_,hQ,ht⟩,⟨_,_,_,_,hR,hr⟩,⟨_,_,hh⟩,hx⟩ := h
  obtain ⟨S⟩ := hQ.attains ht hc.analytic hc.symm univ_mem
  rw [← map_congr (hx.filter_mono (T.narrow_zone i 0))]
  exact (hR.single hr hp i false).mono (map_mono (hP.joint.trans (hh.joints S i)))

namespace Deck
variable {D : L.Deck m ι} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {A p ε δ : ℝ} {d k : ℕ} {i : Fin (n+1)}
local notation "Ω" => late m B
local notation "P" => D.sample bg B

variable {M : ℝ} 
local notation "X" => D.sample bg B
local notation "R" => D.stage bg B
local notation "V" => D.shift bg
local notation "b" => (fun ε t => background bg (V ε t))
local notation "b₀" => (background bg D.seed)

variable {U q R₀ : ℝ} {T : L.Roaming m A R₀ U q 0}
local notation "ℛ" => Moving.points T 0 (Moving.zone T i)

local notation "C" => D.channel bg i T
local notation "t" => (Fin.val i+1)
local notation "g" => D.actual bg ε t

variable [l.NeBot] [m.NeBot] (h : D.At bg ε T) (hR : R₀ ≤ B)
  (H : D.Data bg y M A B p d k) (hu : U < p) (G : D.Bounds bg y A B p U ε d)

variable (hU : 2 ≤ U) (K : D.Charges bg A B p ε)
variable (base : β × ℂ → Point n (ι→ℂ))
local notation "P₀" => (D.raw bg i)
local notation "W₀" => (coord i ∘ P₀)
local notation "W" => (D.phase bg ε)

local notation "Z" => D.route bg ε base
local notation "P₁" => D.previous bg base i
variable (he : D.Held bg A B p ε d) (hr : D.Reaches bg y d)
variable {J : Set (ι→ℂ)} (Q : L.Register bg y)
open Moving Outward
attribute [local irreducible] sampleBorder

variable {S : Set (Deck.SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}
local notation "Q₀" => Outward.single S E
local notation "O" => OnPath (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base


omit [m.NeBot] in
lemma OnPath.single_registration {a : β} (f : O a) (he : f.packet H hU base ∈ E) :
    T.FixedAcceptance H.context H.ample hU W Z Q₀ a := by
  intro hv hw
  obtain ⟨hs,hj⟩ := (f.packet H hU base).accepted he
  exact ⟨fun i => .inl (hs i),fun i => ⟨.inl (.inl (hj i)),i,rfl,false,(f.trial i).narrow_single H.context hU⟩⟩

variable (hs : H.packet base ∈ S) (hf : ∀ᶠ a in m, ∃ f : OnPath (D:=D) (T:=T) (ε:=ε) (bg:=bg) (y:=y) base a, f.packet H hU base ∈ E)
include h hR H hu G hU K hs hf

theorem Bounds.single_visits (hj : ∃ F ⊆ J,T.Endpoints Z F) :
    T.Visits W Z (Q₀).panel J ∧ T.TravelsIndividually W Z (Q₀).panel J ∧ T.OutwardTest (mixed S E) W Z := by
  have hv : T.Visits W Z (Q₀).panel J := by
    obtain ⟨hv,hp⟩ := (H.packet base).accepted (TestPath.FixedSet.register E) hs
    refine ⟨?_,?_,hj,(G.phases h hR H hu K).2.2⟩
    · rintro i _ ⟨F,hF,rfl⟩
      exact G.near h hR H hu hU K ((Q₀).fields_at.mp hF.root _ (hv i))
    intro i F hF
    have hl := G.narrow_large h hR H hu K (i:=i)
    have hi := (G.trial h hR H hu (i:=i)).narrow_single H.context hU
    have hi' : L.SingleBorder y bg i false (map (D.raw bg i) (T.narrow i 0)) := by
      rw [← map_congr (G.narrow h hR H (i:=i)).2.1];exact hi
    exact G.crosses h hR H base (.inl rfl) hl
      (hF.checked.2.1 _ ⟨.inl (hp i _ hl (G.inward (m:=m) h hR H hu hU)),i,rfl,false,hi'⟩)
  refine ⟨hv,?_,G.outward h hR H hu K base hs⟩
  have ha : ∀ᶠ a in m,T.FixedAcceptance H.context H.ample hU W Z Q₀ a :=
    hf.mono fun _ ⟨f,hf⟩ => f.single_registration H hU base hf
  exact visit_each («X»:=Z) H.context H.ample hU (fun _ => G.restores h hR H K)
    (fun i => hf.mono fun _ ⟨f,_⟩ => f.track i) (fun i => hf.mono fun _ ⟨f,_⟩ => f.trial i)
    (hf.mono fun _ ⟨f,_⟩ => f.similar) ha hj

theorem Bounds.single_traverse (hj : ∃ F ⊆ J,T.Endpoints Z F) (hz : ∀ᶠ x in T.points 0 (T.zone 0),(base x).1 0 = T.Z 0 x)
    {F : Tree n (ι→ℂ) (n+1)} (hF : (Q₀).panel.Fits J F) : T.Traversal W Z J F := by
  obtain ⟨hv,hi,_⟩ := G.single_visits h hR H hu hU K base hs hf hj
  exact hv.traversal hi (G.phases h hR H hu K).1 hz hF

end Deck
end Hilbert16.Flags.Layout

namespace Hilbert16.Flags.Layout.Deck
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n d k : ℕ}
  {L : Layout f l n} {A B p q M : ℝ} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι→ℂ) → ℂ} {y : ι→ℝ} [l.NeBot]

variable (j : Junction n (ι→ℂ)) {m : Filter j.ι} {T : L.TargetFamily m B (Y:=ι→ℂ)}
  {D : L.Deck m ι} {base : j.ι × ℂ → Point n (ι→ℂ)}
  {S : Set (SampleSet L bg y)} {E : Set (TestPath.FixedSet L bg y)}

attribute [local irreducible] sampleBorder
theorem Contains.single_transition (h : D.Contains bg T A p q) (H : D.Data bg y M A B q d k)
    (hH : H.packet base ∈ S) (hs : ∀ δ>0,j.l ≤ T.overlap A p i δ)
    (hb : D.raw bg i ∘ T.select =ᶠ[j.l] j.before)
    (ha : D.previous bg base i ∘ T.select =ᶠ[j.l] j.after)
    (hp : j.phase =ᶠ[j.l] coord i ∘ j.before) {side : Bool}
    (ht : L.SingleBorder y bg i side (map j.before j.l)) :
    ∃ e ∈ (Outward.single S E).edge i.val,j.Refines e := by
  let s := map T.select j.l
  have hv : ∀ δ>0,s ≤ D.overlap bg B i A q δ := fun δ hd =>
    (h.overlap (half_pos hd) (half_lt_self hd)).mono_left (hs _ (half_pos hd))
  have he : (coord i ∘ D.raw bg i) ∘ T.select =ᶠ[j.l] j.phase := (hb.fun_comp (coord i)).trans hp.symm
  have hr : Tendsto (Complex.re ∘ coord i ∘ D.raw bg i) s atTop :=
    tendsto_map'_iff.mpr (j.large.congr' (he.symm.fun_comp Complex.re))
  have hu : Tendsto (D.raw bg i) s (L.sampleBorder y bg i side) := tendsto_map'_iff.mpr ((show Tendsto j.before j.l _ from ht.le).congr' hb.symm)
  let P := H.packet base
  let e := D.junction bg base i s hr
  refine ⟨e,?_,?_⟩
  · have hv' : map (D.raw bg i) s ≤ map j.before j.l := by
      unfold s;rw [map_map,map_congr hb]
    refine ⟨?_,i,rfl,side,ht.mono hv'⟩
    cases side
    · exact .inl (.inr ⟨P,hH,i,rfl,s,hr,⟨hv,hu⟩,rfl⟩)
    have hc : P.trace i s hr ∈ Outward.samples S E i := .inl ⟨P,hH,s,hr,hv,rfl⟩
    exact .inr ⟨i,rfl,.rfl,fun x => (D.a x.1,x.2),tendsto_inf.mpr
      ⟨Outward.enters hc,tendsto_comap_iff.mpr hu⟩⟩
  intro R hR
  change ∀ᶠ x in j.l,(j.phase x,j.before x,j.after x) ∈ R
  change ∀ᶠ x in j.l,(((coord i ∘ D.raw bg i) ∘ T.select) x,(D.raw bg i ∘ T.select) x,
    (D.previous bg base i ∘ T.select) x) ∈ R at hR
  filter_upwards [hR,hb,ha,he] with x hx hb ha hp
  rwa [hp,hb,ha] at hx

end Hilbert16.Flags.Layout.Deck


