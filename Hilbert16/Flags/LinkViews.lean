module

public import Hilbert16.Flags.LinkChord

@[expose] public section

/-! The upper and lower observations of a new transition
are restrictions of old observations. The two observations
need not come from the same old transition. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify TrialSegment Implicit
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {y : ι→ℝ}
  {P : Profile n ι} {C R : L.Register bg y} {v : ι→ℂ} {J : Set (ι→ℂ)}
  {j k : Junction n (ι→ℂ)} {s : j.ι→ℂ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)

variable [l.NeBot] {M : ℝ} (hc : L.FreezeContext M y bg)
  {H : L.Register bg y} {D : Tree n (ι→ℂ) (n+1)} {F : (ι→ℂ)→L[ℂ]ℂ}
  {Z' : Set (Deck.SampleSet L bg y)} {E' : Set (TestPath.FixedSet L bg y)} {G : Set (L.RaySet bg y)}
  {side : Bool} {tr : j.ι→α × ℂ}
local notation "𝓡" => (Outward.triple Z' E' G)
local notation "𝓛" => (P.PassageLink Z' E' G i v D F j.before j.after tr j.l)
attribute [local irreducible] sampleBorder
include hc

theorem PassageLink.after (h : 𝓛) (hi : i≠0) (ho : L.SingleBorder y bg i side (map j.before j.l))
    (hf : (𝓡).Fewer C) : ∃ k∈C.edge i.val,map j.after j.l ≤ map k.after k.l := by
  obtain ⟨hu,hh,_,h₀,_⟩ := h.segment hi
  have hq : Tendsto Prod.fst (zone j.l) j.l := tendsto_fst
  have ho' := hh.single hc (ho.mono (show map (j.before ∘ Prod.fst) (zone j.l) ≤
    map j.before j.l from tendsto_map.comp hq))
  obtain ⟨k,hk,ht⟩ := (hu.pairs side ho').fewer hf
  refine ⟨k,hk,fun S hS => ?_⟩
  have hz : ∀ᶠ x in zone j.l,P.lowerAlong L bg i v F (j.before x.1) (j.after x.1) x.2 ∈ S :=
    ht (show {x | x.2.2∈ S} ∈ k.inputs from hS)
  change ∀ᶠ x in j.l,j.after x∈S
  filter_upwards [eventually_prod_principal_iff.mp hz,h₀] with x hx he
  simpa only [lowerAlong,Complex.ofReal_zero,zero_mul,swing,ite_eq_right hi,he] using hx 0 ⟨le_rfl,zero_le_one⟩

theorem observed_link_fields (hl : C.Linked) (hw : C.Watches hc) (hf : (𝓡).Fewer C)
    (h : ∀ i : Fin (n+1),∀ j ∈ H.edge i.val,∃ tr,P.PassageLink Z' E' G i v D F j.before j.after tr j.l)
    (hH : H.Linked) (he : C.panel.fields (i.val+1) ≤ H.panel.fields (i.val+1)) :
    C.panel.fields (i.val+1) ≤ (H.observed hc).panel.fields (i.val+1) := by
  intro U hU
  refine (H.observed hc).fields_at.mpr fun s hs => ?_
  rcases hs with hs|⟨j,hj,b,hu,rfl⟩|⟨p,j,hj,hp,hh,b,hu,rfl⟩
  · exact H.fields_at.mp (he hU) _ hs
  · obtain ⟨_,ht⟩ := h _ _ hj
    obtain ⟨k,hk,hh⟩ := ht.retie hu (hH _ _ hj).1.1 hf
    have hv : C.Views i i j.before j.l := Register.views_upper hc hl hw hk hh.before
    exact .of_forall fun _ => hv.formulas U hU
  have hp' : p≠0 := by intro he;rw [he,Fin.val_zero] at hp;omega
  obtain ⟨_,ht⟩ := h p j hj
  obtain ⟨_,ho⟩ := (hH _ _ hj).2
  obtain ⟨k,hk,ha⟩ := ht.after hc hp' ho hf
  have hv := Register.views_lower hc hl hw hk hp ha
  exact .of_forall fun _ => hv.formulas U hU

end Hilbert16.Flags.Layout.Profile
