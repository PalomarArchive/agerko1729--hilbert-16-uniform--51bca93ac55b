module

public import Hilbert16.Flags.Intrinsic.RawArrival

@[expose] public section

/-! Projection of a moving sample to a family of restored
high-order requests over the original anchors. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  (F : SampleSet L bg y) (P : Profile n ι) (b : (ι→ℂ) → (ι→ℂ)) (k : ℕ)
local notation "Y" => (ι→ℂ)
local notation "m₀" => late F.m F.B
attribute [local irreducible] Moving.points sampleBorder

structure DeckArrival where
  target : L.TargetFamily m₀ F.B («Y»:=ι→ℂ)
  pilot : F.β × ℂ → Y
  arc : F.β × ℂ → ℂ → Y
  anchor : target.anchor=F.D.a ∘ Prod.fst
  place : target.place=Prod.snd
  near : Tendsto pilot m₀ (𝓝 (lift y))
  offset : ∀ᶠ x in m₀,target.ord x - pilot x ∈ P.offsets
  origin : P.Origin bg y target arc k
  bottom : F.base = fun x => L.jointPoint bg (F.D.a x.1) (x.2,b (pilot x))
  read : ∀ i : Fin (n+1),F.D.raw bg i=P.regained bg target i
  active : ∀ i δ η,0 ≤ δ → δ < η → F.D.active bg F.B i F.A F.p δ ≤ target.part F.A (F.p+1) i η

variable {F P b k} {g : α→ℂ×(ι→ℂ)→ι→ℂ}
local notation "H" => DeckArrival F P b k

theorem Generates.arrives [l.NeBot] (h : Generates L bg y P g b k F)
    (hg : Carrier L F.B y bg P g y) (hk : F.d ≤ k) : Nonempty H := by
  obtain ⟨φ,hm,hφ,hD,hb⟩ := h
  let χ := state g F.D.a φ
  let D := restored P L bg F.D.a F.D.far F.d k χ φ
  let T := D.scene bg F.B (fun x => predictFrom k (χ x) (φ x))
  have ht := (hg.fromPilot (hφ F.B) F.D.far).1
  have hp : 0 < k := by have := F.H.reserve;omega
  have he : F.D = D := hD
  refine ⟨T,uncurry φ,χ ∘ Prod.fst,rfl,rfl,(hφ _).limit,?_,ht.origin F.H.context hp,hb,?_,?_⟩
  · exact (ht.pilot.within ht.seam k).mono fun _ h => h.self_of_nhds
  · intro i;rw [he];rfl
  intro i δ η hd hu
  rw [he]
  exact ht.active F.H.context F.H.ample F.H.low (by linarith [F.H.room]) hk (lt_add_one F.p) hd hu

lemma DeckArrival.overlap (h : H) (i : Fin (n+1)) {s : Filter (F.β × ℂ)}
    (hs : ∀ η>0,s ≤ F.D.overlap bg F.B i F.A F.p η) (η : ℝ) (hη : 0<η) :
    s ≤ h.target.part F.A (F.p+1) i η ⊓ h.target.part F.A (F.p+1) (prev i) η := by
  refine (hs _ (half_pos hη)).trans (inf_le_inf ?_ ?_)
  · exact h.active _ _ _ (half_pos hη).le (half_lt_self hη)
  exact h.active _ _ _ (half_pos hη).le (half_lt_self hη)

end Hilbert16.Flags.RealProfile
