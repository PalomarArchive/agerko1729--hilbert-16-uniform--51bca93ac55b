module

public import Hilbert16.Flags.Intrinsic.RawFlank
public import Hilbert16.Flags.Variations.TriplePair

@[expose] public section

/-! Test transitions generated from real pilots respect reflection
and have exponential separation of their ordinary rows. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι}
  {b : (ι→ℂ) → (ι→ℂ)} {g : α→ℂ×(ι→ℂ)→ι→ℂ} {k : ℕ} {M : ℝ}
attribute [local irreducible] Moving.points sampleBorder
local notation "G" => rawGate L bg y P g b
local notation "R" => rawTriple L bg y P g b
variable [l.NeBot] (t : PanelGate l)

theorem rawTriple_linked : ((R).register t).Linked := by
  refine Outward.triple_paired ?_ ?_
  · rintro _ ⟨_,_,h,_,_⟩;exact h.2.1
  rintro _ ⟨F,d,k,v,h,_,_,_,rfl⟩
  exact h.2.1.delay v

variable (hb : AnalyticAt ℂ b (lift y)) (hc : b (lift y)=lift y) (hr : ∀ᶠ z in 𝓝 (lift y),b (star z)=star (b z))
include hb hc hr

omit [l.NeBot] in
theorem rawGate_symmetric : (G).Symmetric := by
  refine ⟨?_,?_⟩
  · rintro k F ⟨φ,hm,hφ,_,he⟩
    have hz : ∀ᶠ z in 𝓝 (b (lift y)),∀ j,L.dep j → bg j (star z) = star (bg j z) := hc.symm ▸ F.H.symmetry
    have ht := (hφ F.B).end_mirror (a:=F.D.a) hb hr hz
    refine ⟨?_,?_⟩
    · unfold SampleSet.Reflects
      rw [he]
      exact .of_forall fun _ => ht.filter_mono inf_le_left
    rw [he]
    exact .of_forall fun x => congrArg Complex.exp (L.free_path_independent _ _ _ _ L.zero_free)
  rintro d k F h
  obtain ⟨u⟩ := GeneratesRay.arrives h
  exact ⟨h.1,u.zero_slot⟩

theorem rawTriple_mirrored (hM : L.FreezeContext M y bg) : ((R).register t).Mirrored := by
  have h : (G).Symmetric := rawGate_symmetric hb hc hr
  refine Outward.triple_mirrored (fun _ ⟨k,hp,_⟩ => (h.samples k _ hp).1)
    (fun _ ⟨d,k,hp,_,_⟩ => (h.individuals d k _ hp).1) ?_ hM
    (fun _ ⟨k,hp,_⟩ => (h.samples k _ hp).2) (fun _ ⟨d,k,hp,_,_⟩ => (h.individuals d k _ hp).2) ?_
  · rintro _ ⟨F,d,k,v,hp,_,_,_,rfl⟩
    exact hp.1.delay v
  rintro _ ⟨F,d,k,v,hp,_,_,_,rfl⟩
  obtain ⟨u⟩ := GeneratesBatch.arrives hp v
  exact u.zero_slot

end Hilbert16.Flags.RealProfile
