module

public import Hilbert16.Flags.Intrinsic.Readiness
public import Hilbert16.Flags.Intrinsic.TripleLimits

@[expose] public section

/-! The terminal projection lands in a compact part of the
prescribed ordinary chart. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.RealProfile
open Transfer Complexify Layout Layout.Deck
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {P : Profile n ι}
  {g : α → ℂ × (ι→ℂ) → ι→ℂ} {M : ℝ}
attribute [local irreducible] Moving.points sampleBorder
local notation "Y" => (ι→ℂ)
local notation "b" => P.ordinary L bg
local notation "G" => rawGate L bg y P g b
local notation "R" => rawTriple L bg y P g b

variable {β : Type} {m : Filter β} {A B U p : ℝ} {r : Option ℝ} {T : L.Moving m A B U p r}
  {a : α} {Z : ℕ → β × ℂ → Point n (ι→ℂ)} {k : ℕ} {J : Set (ι→ℂ)}
  {D : Tree n (ι→ℂ) (n+1)} (h : Readiness L bg y P g M)
local notation "c" => D.centerValue (lift y)

lemma Arrival.ends (hv : Arrival T bg y P a b Z k) (ho : P.OrdinaryReady (lift y))
    (hj : b ⁻¹' J ∈ 𝓝 (lift y)) : ∃ K ⊆ J,T.Endpoints Z K := by
  obtain ⟨u,hu,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hj (ho.analytic (L:=L) (bg:=bg)).eventually_analyticAt)
  refine ⟨b '' Metric.closedBall (lift y) u,image_subset_iff.mpr fun _ hx => (he hx).1,
    (isCompact_closedBall _ _).image_of_continuousOn (fun _ hx => (he hx).2.continuousAt.continuousWithinAt),?_⟩
  rw [hv.bottom]
  exact (hv.near.eventually (Metric.closedBall_mem_nhds (lift y) hu)).mono fun _ hx => ⟨_,hx,rfl⟩

lemma Arrival.limit (hv : Arrival T bg y P a b Z k) (ho : P.OrdinaryReady (lift y))
    (hh : ContinuousAt D.centerValue (lift y)) :
    Tendsto (fun x => D.centerValue (Z 0 x).2) (T.points 0 (T.zone 0)) (𝓝 c) := by
  rw [hv.bottom]
  have ht := (ho.analytic (L:=L) (bg:=bg)).continuousAt.tendsto.comp hv.near
  rw [ho.value] at ht
  exact hh.tendsto.comp ht

lemma Generates.ends {F : SampleSet L bg y} (hf : Generates L bg y P g b k F)
    (hj : b ⁻¹' J ∈ 𝓝 (lift y)) : ∀ᶠ x in late F.m F.B,(F.base x).2 ∈ J := by
  obtain ⟨φ,_,hv,_,he⟩ := hf
  rw [he]
  exact (hv F.B).limit.eventually hj

lemma Generates.limit {F : SampleSet L bg y} (hf : Generates L bg y P g b k F)
    (ho : P.OrdinaryReady (lift y)) (hh : ContinuousAt D.centerValue (lift y)) :
    Tendsto (fun x => D.centerValue (F.base x).2) (late F.m F.B) (𝓝 c) := by
  obtain ⟨φ,_,hv,_,he⟩ := hf
  rw [he]
  have ht := (hv F.B).end_limit (L:=L) (bg:=bg) (a:=F.D.a) (ho.analytic (L:=L) (bg:=bg))
  rw [ho.value] at ht
  exact hh.tendsto.comp ht

include h in
theorem Readiness.ends [l.NeBot] (t : PanelGate l) (hj : b ⁻¹' J ∈ 𝓝 (lift y)) : ((R).register t).EndsIn J := by
  refine Outward.triple_ends (fun _ ⟨k,hk,_⟩ => Generates.ends hk hj) ?_ ?_
  · rintro _ ⟨_,_,he,_,_⟩
    obtain ⟨hv⟩ := GeneratesRay.arrives he
    obtain ⟨K,hK,hv⟩ := hv.ends h.ready hj
    exact hv.mem.mono fun _ hx => hK hx
  rintro _ ⟨F,d,k,u,hf,_,_,_,rfl⟩
  obtain ⟨hv⟩ := GeneratesBatch.arrives hf u
  obtain ⟨K,hK,hv⟩ := hv.ends h.ready hj
  exact hv.mem.mono fun _ hx => hK hx

end Hilbert16.Flags.RealProfile
